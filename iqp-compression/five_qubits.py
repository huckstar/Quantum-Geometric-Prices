"""Exact check of the five-wire example in Fig. 1. Requires Python 3.10+.

Wire i (numbered from 0) occupies bit i. Coefficients are ordered by
lexicographic triples. All probabilities have denominator 1024.
"""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction

def law(c):
    triples = list(combinations(range(5), 3))
    gates = [sum(1 << i for i in t) for j,t in enumerate(triples) if (c >> j) & 1]
    signs = [(-1)**sum((x & g) == g for g in gates) for x in range(32)]
    return tuple(sum(s * (-1)**((x & y).bit_count()) for x,s in enumerate(signs))**2
                 for y in range(32))

def main():
    buckets = defaultdict(list)
    for c in range(1024):
        p = law(c)
        assert sum(p) == 1024
        buckets[p].append(c)
    assert len(buckets) == 708
    sizes = Counter(map(len, buckets.values()))
    assert sizes == Counter({1: 672, 6: 20, 7: 10, 27: 6})
    print('Class size -> number of distinct laws', dict(sorted(sizes.items())))
    # With the figure's one-based wire labels, 12, 13 and 68 encode
    # [125]+[134], [125]+[134]+[123] and [125]+[234], respectively.
    assert law(12) == law(13) == (400, 144) + (16,) * 30
    assert law(68) == (400, 16, 144) + (16,) * 29
    min_l1 = min(sum(abs(x-y) for x,y in zip(p,q))
                 for p,q in combinations(buckets,2))
    assert min_l1 == 256
    print('Minimum TV between distinct laws', Fraction(min_l1, 2048))
    print('Figure 1 checked for coefficient masks 12, 13 and 68.')
    loss = Fraction(708-512, 1024) * Fraction(1,16)
    print('Mean error lower bound for 9 bits',loss,float(loss))
    assert loss > Fraction(1,100)

if __name__ == '__main__':
    main()
