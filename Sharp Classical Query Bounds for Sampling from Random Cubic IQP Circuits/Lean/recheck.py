"""Check the project from source in an empty build tree. Requires Python 3.9+."""
import os, sys, subprocess, re, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
root = Path(__file__).resolve().parent
os.chdir(root)
source = Path("GeometricPriceLean")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.19.0," not in version:
    raise SystemExit(f"Expected the pinned 4.19.0 toolchain, found {version}")
print(version, flush=True)

def check_module(name, dest, env):
    out = dest / (name + ".olean")
    out.parent.mkdir(exist_ok=True, parents=True)
    args = ["lean", "-j2", "-DwarningAsError=true", "-o", str(out), name + ".lean"]
    subprocess.run(args, env=env, check=True)
    print(f"OK {name}", flush=True)

def check_all(dest, env):
    pending = {}
    for p in source.glob("*.lean"):
        deps = re.findall(r"^import GeometricPriceLean\.(\w+)", p.read_text(encoding="utf-8"), flags=re.M)
        pending[p.stem] = set(deps)
    total = len(pending)
    running, complete = {}, set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while pending or running:
            ready = sorted((m for m,d in pending.items() if d <= complete), key=lambda m:(m!="IQPGrid",m))
            for name in ready[:3-len(running)]:
                del pending[name]
                running[pool.submit(check_module, str(source / name), dest, env)] = name
            if not running: raise RuntimeError(f"Missing or cyclic imports {pending}")
            for task in wait(list(running), return_when=FIRST_COMPLETED).done:
                task.result()
                complete.add(running.pop(task))
    print(f"Checked {total} proof modules.", flush=True)
    check_module("GeometricPriceLean", dest, env)
    subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"], env=env, check=True)
    result = subprocess.check_output(["lean","-DwarningAsError=true","Statements.lean"],env=env,text=True)
    if result.strip() != Path("statements.txt").read_text(encoding="utf-8").strip():
        print("Review the selected statements. Printed output changed.", file=sys.stderr)
        sys.exit(1)
    print("Selected statement types match the supplied record.", flush=True)

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix=".recheck-", dir=root) as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + os.pathsep + env.get("LEAN_PATH", "")
        check_all(Path(temp),env)
