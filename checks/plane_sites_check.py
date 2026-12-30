"""Exact witnesses for the planar lens argument in BIT-COST.md.

Use rationals between certified root brackets. The published cutting
theorem controlling the number of chosen pairs is external.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt
from random import Random

if __package__:
    from .private_bits_check import at_site, cut, evaluate
else:
    from private_bits_check import at_site, cut, evaluate


def root(a, b, c, side):
    """Key and rational bracket for a root, including shared endpoints."""
    assert a > 0
    g = gcd(a, b, c)
    a, b, c = a//g, b//g, c//g
    disc = b*b-4*a*c
    assert disc > 0
    if isqrt(disc)**2 == disc:
        value = Q(-b+side*isqrt(disc), 2*a)
        return value, (value, value)
    # A primitive irreducible quadratic and the side specify the root.
    scale = 1 << 36
    z = isqrt(disc*scale**2)
    bracket = tuple(sorted(Q(-b*scale+side*t, 2*scale*a) for t in (z, z+1)))
    return (a, b, c, side), bracket


def verify(rows):
    n = len(rows)
    spans = {}
    brackets = {}
    for j, i in combinations(range(n), 2):
        a, b, c = (s-t for s, t in zip(rows[i], rows[j], strict=True))
        ends = []
        for side in (-1, 1):
            key, bracket = root(a, b, c, side)
            brackets[key] = bracket
            ends.append(key)
        spans[i, j] = ends
    ordered = sorted(brackets, key=brackets.get)
    for left, right in zip(ordered, ordered[1:]):
        assert brackets[left][1] < brackets[right][0]
    rank = {key: i for i, key in enumerate(ordered)}
    lenses = {e: (rank[l], rank[r]) for e, (l, r) in spans.items()}
    # Divide by 1+x^2. A common addition puts every form above zero.
    offset = 1 + 2*max(abs(y) for row in rows for y in row)
    forms = [(offset+Q(a+c, 2), (Q(a-c, 2), Q(-b, 2))) for a, b, c in rows]
    # u=((1-x^2)/(1+x^2),2x/(1+x^2)), so the y coefficient is -b/2.
    readers = [cut(form) for form in forms]
    audiences = set()

    def samples(u, touched=None):
        levels = [evaluate(form, u) for form in forms]
        perm = sorted(range(n), key=levels.__getitem__)
        if touched is None:
            assert perm == list(range(n))
        assert len(set(levels)) == n
        for k in range(1, n):
            x, y = perm[k-1], perm[k]
            if touched is None or x in touched or y in touched:
                seen = at_site(readers, u, (levels[x]+levels[y])/2, set(perm[:k]))
                audiences.add(seen)

    samples((Q(-1), Q(0)))
    pending = set(spans)
    chosen = []
    while pending:
        pair = min(pending, key=lambda e: (lenses[e][1], e))
        l, r = lenses[pair]
        assert l < r
        x = (brackets[ordered[r-1]][1]+brackets[ordered[r]][0])/2
        samples(((1-x*x)/(1+x*x), 2*x/(1+x*x)), pair)
        chosen.append(pair)
        covered = {e for e in pending if set(e).intersection(pair) and lenses[e][0] < r}
        for i, j in covered:
            assert any(i in a and j not in a for a in audiences)
        assert pair in covered
        pending -= covered
    for e, f in combinations(chosen, 2):
        if set(e).intersection(f):
            assert lenses[e][1] <= lenses[f][0]
    assert len(audiences) <= n-1+4*len(chosen)
    for i in range(n):
        for j in range(n):
            assert i == j or any(i in a and j not in a for a in audiences)
    return len(chosen), len(audiences)


if __name__ == '__main__':
    rng = Random(1729)
    tested = selected = sites = 0
    for n in range(2, 17):
        # Two common crossings, a common right endpoint, and less
        # degenerate families with varying widths and root orders.
        cases = [
            [(i, 0, -i) for i in range(n)],
            [(i, i*i, 0) for i in range(n)],
            [(i, 0, -i*i) for i in range(n)],
            [(i, -10*i, i*i) for i in range(n) if i < 12],
        ]
        for _ in range(8):
            cases.append([(i, rng.randrange(-80, 81), -9*i+rng.randrange(9))
                          for i in range(n)])
        for rows in cases:
            count, size = verify(rows)
            if rows == cases[0]:
                assert size == 2*n-2
            tested += 1
            selected += count
            sites += size
    print(f'{tested} arrangements, {selected} greedy pairs and {sites} distinct audiences.')
