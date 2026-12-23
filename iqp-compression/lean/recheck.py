"""Compile the project's Lean sources into an empty temporary directory, then audit."""
import concurrent.futures as cf
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

def main():
    root = Path(__file__).resolve().parent
    os.chdir(root)
    sources = [*sorted(Path('NL').glob('*.lean')), Path('NL.lean')]
    files = {'.'.join(p.with_suffix('').parts): p for p in sources}
    plan = TopologicalSorter({
        mod: re.findall(r'^import (NL(?:\.\w+)*)$', src.read_text(), re.M)
        for mod,src in files.items()
    })
    plan.prepare()
    workers = int(os.environ.get('JOBS', '3'))
    with TemporaryDirectory(prefix='iqp-lean-') as tmp:
        output = Path(tmp)
        (output/'NL').mkdir()
        env = os.environ.copy()
        env.setdefault('LEAN_NUM_THREADS','2')
        env['LEAN_PATH'] = os.pathsep.join(filter(None, (tmp,env.get('LEAN_PATH'))))

        def run(*args):
            result = subprocess.run(['lean', *args], env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(result.stdout)
            return result.stdout

        def compile_one(mod):
            src = files[mod]
            line = run('-DwarningAsError=true','-o',str(output/src.with_suffix('.olean')),str(src))
            if line.strip():
                print(line, flush=True)
            print(mod, 'OK', flush=True)

        print(run('--version').strip(),flush=True)
        with cf.ThreadPoolExecutor(workers) as pool:
            pending = {}
            while plan.is_active():
                for mod in plan.get_ready():
                    pending[pool.submit(compile_one,mod)] = mod
                done,_ = cf.wait(pending,return_when=cf.FIRST_COMPLETED)
                for job in done:
                    job.result()
                    plan.done(pending.pop(job))
        print('All project imports rebuilt. Auditing dependencies.',flush=True)
        print(run('-DwarningAsError=true','Audit.lean'),end='')

if __name__ == '__main__':
    main()
