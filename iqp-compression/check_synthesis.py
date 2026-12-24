"""Finite tests of Theorem 7. Python 3.10+, no external dependencies.

Check the cubic diagonal on every computational-basis input for the test
instances. The surrounding H layers and public degree <= 2 phase can be
attached unchanged. The circuit code tests wire addresses, anchor masks,
port order and the length bound by round-trip decoding.
"""
from collections import defaultdict
from itertools import combinations
from math import comb, log2, ceil
from random import Random

ARITY = {"H": 1, "Z": 1, "CZ": 2, "CX": 2, "CCZ": 3}
KINDS = list(ARITY)


def compile_cubic(m, triples, b):
    gates = []
    for start in range(0, m, b):
        groups = defaultdict(list)
        for i, j, k in sorted(triples):
            if start <= k < start+b:
                groups[i, j].append(k)
        masks = defaultdict(list)
        for pair, S in groups.items():
            masks[tuple(S)].append(pair)
        for S, pairs in masks.items():
            v = S[0]
            compute = [("CX", (k, v)) for k in S[1:]]
            gates.extend(compute)
            gates.extend(("CCZ", (i, j, v)) for i, j in pairs)
            gates.extend(reversed(compute))
    return gates


def encode(gates, m):
    width = (m-1).bit_length()
    depths = [0]*m
    levels = defaultdict(list)
    for op, wires in gates:
        assert len(wires) == len(set(wires)) == ARITY[op]
        d = 1 + max(depths[w] for w in wires)
        for w in wires:
            depths[w] = d
        levels[d].append((op, wires))
    previous = set(range(m))
    bits = []
    for d in range(1, 1+len(levels)):
        row = levels[d]
        anchors = {min(previous.intersection(ws)): (op, ws) for op, ws in row}
        assert len(anchors) == len(row)
        bits.append("1")
        bits.extend("1" if w in anchors else "0" for w in sorted(previous))
        previous = set()
        for a, (op, ws) in sorted(anchors.items()):
            bits.extend([format(KINDS.index(op), "03b"), format(ws.index(a), "02b")])
            bits.extend(format(w, "0%db" % width) for w in ws if w != a)
            previous.update(ws)
    bits.append("0")
    return "".join(bits)


def decode(bits, m):
    width = (m-1).bit_length()
    i, out, previous = 0, [], set(range(m))

    def get(w):
        nonlocal i
        i += w
        return int(bits[i-w:i], 2)

    while get(1):
        anchors = [w for w in sorted(previous) if get(1)]
        previous = set()
        for a in anchors:
            op, port = KINDS[get(3)], get(2)
            ws = [get(width) for _ in range(ARITY[op]-1)]
            ws.insert(port, a)
            assert not previous.intersection(ws)
            previous.update(ws)
            out.append((op, tuple(ws)))
    assert i == len(bits)
    return out


def check_round_trip(gates, m):
    code = encode(gates, m)
    result = decode(code, m)
    assert len(code) <= 1 + m + len(gates)*(2*(m-1).bit_length()+9)
    for w in range(m):
        assert [g for g in gates if w in g[1]] == [g for g in result if w in g[1]]
    return result


def check(m, triples, b):
    gates = compile_cubic(m, triples, b)
    cc = sum(op == "CCZ" for op, _ in gates)
    assert cc*b <= comb(m, 3)+2*b*comb(m-1, 2)
    assert len(gates)-cc <= 2*b*ceil(m/b)*2**b
    gates = check_round_trip(gates, m)
    # Pack the truth table of each Boolean function into a Python integer.
    words = [sum(((x >> w) & 1) << x for x in range(1 << m)) for w in range(m)]
    expected = 0
    for i, j, k in triples:
        expected ^= words[i] & words[j] & words[k]
    phase = 0
    state = words.copy()
    for op, ws in gates:
        if op == "CX":
            a, z = ws
            state[z] ^= state[a]
        else:
            assert op == "CCZ"
            i, j, k = ws
            phase ^= state[i] & state[j] & state[k]
    assert state == words and phase == expected


if __name__ == "__main__":
    rng = Random(20261224)
    count = 0
    for m in range(3, 6):
        T = list(combinations(range(m), 3))
        for mask in range(1 << len(T)):
            X = {g for j, g in enumerate(T) if (mask >> j) & 1}
            for b in range(1, m+1):
                check(m, X, b)
                count += 1
    print(f"Exhaustive cubic cases through five wires, all block sizes: {count} passed")
    for m in range(6, 13):
        T = list(combinations(range(m), 3))
        b = int(2*log2(m)-2*log2(log2(m)))
        for trial in range(12):
            X = {g for g in T if trial == 0 or rng.randrange(2)}
            for size in (b, m):
                check(m, X, size)
                count += 1
    print(f"All cubic instances and block sizes tested: {count} passed")
    for m in range(3, 43):
        for trial in range(12):
            gates = []
            for _ in range(rng.randrange(200)):
                op = rng.choice(KINDS)
                gates.append((op, tuple(rng.sample(range(m), ARITY[op]))))
            check_round_trip(gates, m)
    print("Additional mixed circuit encodings checked on every wire: 480 passed")
