"""Exact finite calculations for notes/REGULARITY.md.

The checks concern the incidence orders, graph embeddings and barrier
inequalities. Existence and gluing of smooth functions are analytic proofs.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def squared(p, q=(0, 0, 0)):
    """Coordinates on unit vectors at 120 degrees and a normal of length 1/2."""
    a, b, c = (x-y for x, y in zip(p, q, strict=True))
    return a*a + b*b - a*b + Q(c*c, 4)


def incidence(n):
    v = [(1, 0, 0), (0, 1, 0), (-1, -1, 0), (0, 0, 1), (0, 0, -1)][:n]
    balls = []
    for i, j in combinations(range(n), 2):
        if j <= 2:
            center, radius2 = tuple(-2*x for x in v[3-i-j]), Q(7, 2)
        elif i == 3:
            center, radius2 = (0, 0, 0), Q(1, 2)
        else:
            center = tuple(x+y for x, y in zip(v[i], v[j], strict=True))
            radius2 = Q(3, 2)
        for k, vertex in enumerate(v):
            assert squared(center, vertex) != radius2
            assert (squared(center, vertex) < radius2) == (k in (i, j))
        balls.append((center, radius2))
    for (a, r), (b, s) in combinations(balls, 2):
        # Distance between centers exceeds the difference of the radii.
        z = r+s-squared(a, b)
        assert z <= 0 or z*z < 4*r*s
    print(f'K{n}: all vertex-edge tests and {len(balls)} pairwise spacelike edge events.')


def determinant(rows):
    n = len(rows)
    pairs = list(combinations(range(n), 2))
    return sum((-1)**sum(p[i] > p[j] for i, j in pairs) *
               prod(row[p[i]] for i, row in enumerate(rows))
               for p in permutations(range(n)))


def drawings(n):
    """All strict transitive subsets of the fixed linear order."""
    indices = list(range(n))
    pairs = list(combinations(indices, 2))
    ranks = [Q(i+1, n+1) for i in indices]
    for k in (3, 4):
        for v in combinations(ranks, k):
            assert determinant([[x**i for i in range(k)] for x in v]) != 0
    for a, b in combinations(ranks, 2):
        slopes = [(b**k-a**k)/(b-a) for k in (2, 3)]
        assert sum(z*z for z in slopes) < 13
    count = 0
    for mask in range(1 << len(pairs)):
        rel = {edge for i, edge in enumerate(pairs) if (mask >> i) & 1}
        if any((i, j) in rel and (j, k) in rel and (i, k) not in rel
               for i, j, k in combinations(indices, 3)):
            continue
        count += 1
        covers = [(i, k) for i, k in rel if not any(
            (i, j) in rel and (j, k) in rel for j in range(i+1, k))]
        for a in indices:
            values = [-1 if a == i or (a, i) in rel else 1 for i in indices]
            assert all(values[i] >= values[j] for i, j in covers)
            for i in indices:
                # Sign of (F_a(x_i)-t_i)/(2KL delta^2).
                assert (2*values[i]-ranks[i] < 0) == (a == i or (a, i) in rel)
    return count


def bounds():
    """Sample A,V^2,M as input bounds, not estimates of an unknown cutoff."""
    for a, v2, m in product((1, 2, 8), (1, 13, 50), (1, 17, 1000)):
        k = 5 + a*v2
        b = 8*k*k*a*m*m + 4*k*m + 4
        assert 2*(b+2*k-4*k*m) > 16*k*k*a*m*m+4
        for h in (1, 2, 100):
            delta = Q(1, h*(b+2*k+4*k*m))
            t = delta**2
            assert 1-(b+k+1)*t >= Q(1, 2)
            assert (1-(b+k-1)*t)**2*(1+a*v2*t) < (1-b*t)**2
            # On the support d_z b_a = 0 and -M <= partial_u b_a <= 0.
            assert 0 < 1-(b+2*k+4*k*m)*t <= 1-(b+2*k)*t < 1-(b+k+1)*t
            # Off the support the squared dual norm is convex in partial_u b_a.
            for slope in (-m, m):
                assert (1-(b+2*k-4*k*slope)*t)**2+16*k*k*a*m*m*t < (1-t)**2
    print('81 parameter choices. Path length, both dual norm bounds and tolerance.')


if __name__ == '__main__':
    incidence(3)
    incidence(5)
    counts = [drawings(n) for n in range(1, 7)]
    assert counts == [1, 2, 7, 40, 357, 4824]
    print(f'{sum(counts)} transitive subsets of fixed orders. Slopes, vertices and barriers.')
    bounds()
