"""Check CIRCLE-ORDERS against real circle distances on all orders through size seven."""
from itertools import combinations, permutations, product

from z3 import Abs, And, Bool, Not, Or, Real, SolverFor, sat, unsat


def relabel(n, r):
    # Permute only within each class of equal past and future sizes.
    # The classes are ordered by past size, so the labels are a linear extension.
    parts = {}
    for i in range(n):
        key = (sum(j == i for _, j in r), sum(j == i for j, _ in r))
        parts.setdefault(key, []).append(i)
    for blocks in product(*(permutations(parts[key]) for key in sorted(parts))):
        rank = {x: i for i, x in enumerate(sum(blocks, ()))}
        yield tuple(sorted((rank[i], rank[j]) for i, j in r))


def canonical(n, r):
    return frozenset(min(relabel(n, r)))


def extend(n, orders):
    # Adjoin a new maximal element, putting any downset below it.
    return {canonical(n + 1, r | {(i, n) for i in range(n) if mask >> i & 1})
            for r in orders for mask in range(1 << n)
            if all((mask >> i & 1) or not (mask >> j & 1) for i, j in r)}


def certificate(n, r, circle=True):
    """Find a linear extension avoiding the forbidden ordered patterns."""
    pred = [frozenset(i for i, j in r if j == x) for x in range(n)]

    def bad(last, x):
        if circle:
            return any((a, x) not in r and (c, x) not in r and
                       (a, b) not in r and (b, c) not in r and
                       ((a, c) in r or (b, x) in r)
                       for a, b, c in combinations(last, 3))
        return any((a, x) in r and (a, b) not in r and (b, x) not in r
                   for a, b in combinations(last, 2))

    def search(prefix, left):
        if not left:
            return prefix
        for x in sorted(left):
            if not (left & pred[x]) and not bad(prefix, x):
                result = search(prefix + (x,), left - {x})
                if result is not None:
                    return result
        return None

    return search((), frozenset(range(n)))


def labelled(n, r):
    """How many labellings of this isomorphism type pass the cyclic triple rule?"""
    inc = [{j for j in range(n) if i != j and (i, j) not in r and (j, i) not in r}
           for i in range(n)]
    triples = [(i, j, k) for i, j in r for k in inc[i] & inc[j]]
    # Rotation does not affect any constraint. Fix the rank of vertex 0.
    count = 0
    for p in permutations(range(1, n)):
        f = (0,) + p
        if all((f[j]-f[i]) % n < (f[k]-f[i]) % n for i, j, k in triples):
            count += 1
    # Our input has already been canonically labelled.
    aut = sum(frozenset(e) == r for e in relabel(n, r))
    assert (count*n) % aut == 0
    return count*n // aut


def potentials(n, edges):
    """Least nonnegative labels with label[j] >= label[i] + w for each edge."""
    out = [0] * n
    for _ in range(n - 1):
        for i, j, w in edges:
            out[j] = max(out[j], out[i] + w)
    assert all(out[j] >= out[i] + w for i, j, w in edges)
    return out


def place(order, r):
    # All units in U,V are 1/n, then in T,X they are 1/(2n).
    n = len(order)
    near = {(i, j) for a, x in enumerate(order) for b, y in enumerate(order)
            if a < b and (x, y) not in r
            for i, j in combinations(order[a:b+1], 2)}
    eu, ev = [], []
    for i, j in combinations(order, 2):
        if (i, j) in near:
            ev.extend([(i, j, 1), (j, i, 1-n)])
            eu.append((i, j, 1) if (i, j) in r else (j, i, 1))
        else:
            assert (i, j) in r
            ev.append((i, j, n+1))
    u, v = potentials(n, eu), potentials(n, ev)
    assert max(u) <= n-1 and max(v) <= n*n-1
    # Break ties. The resulting (label, window) is a Shi presentation.
    ranks = sorted((a, i) for i, a in enumerate(u))
    u = [ranks.index((a, i)) for i, a in enumerate(u)]
    fracs = sorted((a % n, i) for i, a in enumerate(v))
    v = [a//n*n + fracs.index((a % n, i)) for i, a in enumerate(v)]
    assert len({a % n for a in v}) == n
    assert {(i, j) for i in range(n) for j in range(n)
            if (u[i] < u[j] and v[i] < v[j]) or v[i]+n < v[j]} == r
    return [(a+b, (a-b) % (2*n)) for a, b in zip(u, v)]


def verify(points, r, period, margin):
    # Check every ordered pair, including the direction of a strict comparison.
    for i, (ti, xi) in enumerate(points):
        for j, (tj, xj) in enumerate(points):
            if i != j:
                d = min(abs(xi-xj), period-abs(xi-xj))
                if (i, j) in r:
                    assert tj-ti-d >= margin
                else:
                    assert d-(tj-ti) >= margin


def real_circle(n):
    """Independent SMT encoding. No extension, null coordinates or grid bounds."""
    s = SolverFor('QF_LRA')
    t = [Real(f't{i}') for i in range(n)]
    x = [Real(f'x{i}') for i in range(n)]
    s.add(t[0] == 0, x[0] == 0)
    for a in x:
        s.add(0 <= a, a < 1)
    rel = {}
    for i, j in combinations(range(n), 2):
        dx, dt = Abs(x[i]-x[j]), t[j]-t[i]
        # Canonical labels extend the order.
        rel[i, j] = b = Bool(f'e{i}_{j}')
        s.add(Or(Not(b), Or(dx < dt, 1-dx < dt)),
              Or(b, And(Abs(dt) < dx, Abs(dt) < 1-dx)))

    def occurs(r):
        assert all(i < j for i, j in r)
        result = s.check(*[b if e in r else Not(b) for e, b in rel.items()])
        assert result in (sat, unsat)
        return result == sat

    return occurs


def crown(m):
    return {(i, m+j) for j in range(m) for i in (j, (j+1) % m)}


def readers(n):
    """Stationary witnesses in HARDNESS, using a common bit opposite the line."""
    period = 32*(n+1)
    z = period//2
    sites = [4*(i+1) for i in range(n)]

    def distance(x, y):
        return min(abs(x-y), period-abs(x-y))

    for a, b in permutations(sites + [z], 2):
        assert distance(a, a) < 1 < 2 < distance(a, b)
    for a, b, c in combinations(sites, 3):
        for x, y in [(a, c), (c, a)]:
            d = distance(x, b)
            assert 1 < d+1 < d+2 < distance(x, y)
            assert d+3 < distance(x, z)


def main():
    orders = {frozenset()}
    for n, total in enumerate([1, 2, 5, 16, 63, 318, 2045], 1):
        orders = extend(n-1, orders)
        assert len(orders) == total
        occurs = real_circle(n)
        bad = []
        line = 0
        total_labelled = 0
        for r in sorted(orders, key=lambda e: tuple(sorted(e))):
            order = certificate(n, r)
            assert occurs(r) == (order is not None), (n, r, order)
            count = labelled(n, r)
            assert bool(count) == (order is not None)
            total_labelled += count
            if order is None:
                bad.append(r)
            else:
                verify(place(order, r), r, 2*n, 2)
            line += certificate(n, r, False) is not None
        print(f'{n} events: {line} line, {total-len(bad)} circle, {total} total, '
              f'{total_labelled} with fixed labels', flush=True)
        assert total_labelled == (n+1)**(n-1)
        assert line == [1, 2, 5, 16, 63, 315, 1956][n-1]
        assert len(bad) == (7 if n == 7 else 0)
        if n == 7:
            assert canonical(n, crown(3)) in bad
            for r in bad:
                print(' excluded:', sorted(r), flush=True)

    for m in range(3, 31):
        readers(m)
        verify([(0, 2*i) for i in range(m)] + [(2, 2*i+1) for i in range(m)],
               crown(m), 2*m, 1)
        # Remove one vertex, keep the unrelated event and a path, then shrink.
        for parity in [0, 1]:
            pts = [(3*((i+parity) % 2), 2*i) for i in range(2*m-1)] + [(0, 4*m)]
            path = {(i, j) for i in range(2*m-1) for j in [i-1, i+1]
                    if (i+parity) % 2 == 0 and 0 <= j < 2*m-1}
            verify(pts, path, 10*m, 1)


if __name__ == '__main__':
    main()
