"""Exact finite tests for notes/SPHERE-COVERS.md.

Test the block profiles with rational arithmetic. For small dimensions also
ask for a counterexample over all real profiles using linear inequalities.
These tests do not formalize the infinite-dimensional arguments.
"""
from fractions import Fraction as Q
from itertools import combinations, product

import z3


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def fill(weights, k, signs, balance):
    """Realize a list of signed rows and the weighted row at the same point."""
    m = len(weights)
    ids = range(m)
    order = sorted(ids, key=weights.__getitem__, reverse=True)
    top = sum(weights[i] for i in order[:k])
    pairs = sum(weights[i] for i in order[:k//2])
    budget = max(2*top-sum(weights), pairs) if balance else pairs
    a = [Q(w) for w in weights]
    sel = [i for i in ids if signs[i]]
    s, u = [Q(0)]*m, [Q(0)]*m
    for i in sel:
        if balance or len(signs[i]) == 2:
            u[i] = Q(1)
    excess = dot(a, u) - budget
    if excess > 0:
        assert balance
        for i in sel:
            if len(signs[i]) == 1:
                take = min(u[i], excess/a[i])
                u[i] -= take
                s[i] = signs[i][0] * take
                excess -= take*a[i]
        assert excess == 0
    else:
        for i in order[:k]:
            take = min(1-u[i], -excess/a[i])
            u[i] += take
            excess += take*a[i]
        assert excess == 0
    c = 0
    if balance:
        unused = [i for i in ids if i not in sel]
        if unused:
            c = -dot(a, s)/sum(a[i] for i in unused)
            for i in unused:
                s[i] = c
        assert dot(a, s) == 0
    else:
        for i in sel:
            if len(signs[i]) == 1:
                s[i] = signs[i][0]*(1-u[i])

    assert all(u[i] >= 0 and abs(s[i])+u[i] <= 1 for i in ids)
    assert all(d*s[i]+u[i] == 1 for i in ids for d in signs[i])
    assert dot(a, u) == budget
    # Realize all scalars with coordinate sums B_i, checking the price
    # of the same witness in the construction on a single copy of l1.
    b = [v-c for v in s]
    shift = dot(a, b)/sum(a) if balance else 0
    assert all(b[i]-shift == s[i] for i in ids)
    assert sum(map(abs, b)) <= 2*k and sum(u) <= 2*k


def profiles():
    total = 0
    for a in [(1,), (1, 1), (1, 1, 1, 1), (1, 2, 3, 4, 5),
              (37, 1, 1, 1, 1), (8, 13, 2, 5, 3, 1), (1000, 501, 1, 1, 3, 7)]:
        for k in range(2, 6):
            for signs in product(((), (1,), (-1,), (-1, 1)), repeat=len(a)):
                if sum(map(len, signs)) > k:
                    continue
                for balance in (True, False):
                    fill(a, k, signs, balance)
                    total += 1
    # Balancing may require many unused scalars but their common value
    # costs no additional coordinates in the lifted construction.
    fill((17, 13)+(1,)*13, 2, [(1,), (1,)]+[()]*13, True)
    print(f'{total} signed selections in two block types and one long balancing case passed.')


def row_norm(s, u, budget):
    return max(max(abs(v)+w for v, w in zip(s, u, strict=True)), sum(u)/budget)


def real_profiles(k, m):
    """All scalar and tail-length profiles in the specified finite block."""
    ids = range(m)
    budget = max(2*k-m, k//2)
    radius = 1 + Q(budget, m)
    s = z3.RealVector('s', m)
    u = z3.RealVector('u', m)
    solver = z3.SolverFor('QF_LRA')
    solver.add(sum(s) == 0)
    for i in ids:
        solver.add(u[i] >= 0, s[i]+u[i] <= 1, -s[i]+u[i] <= 1)
    solver.add(sum(u) <= budget)
    misses = []
    for i in ids:
        v = [Q(int(i == l)) - Q(1, m) for l in ids]
        tail = [Q(int(i == l), m) for l in ids]
        assert row_norm(v, tail, budget) == 1
        assert 1-Q(1, m)+sum(tail) == 1  # lifted cost
        # A disjoint tail realizes the largest possible sum norm.
        rows = [d*(s[l]+v[l]) + u[l] + tail[l] for l in ids for d in (-1, 1)]
        rows.append((sum(u)+sum(tail))/budget)
        misses.append(z3.Or([row > radius for row in rows]))
    solver.add(*misses)
    assert solver.check() == z3.unsat, (k, m)

    # The weight lower bound over the entire probability simplex.
    lam = z3.RealVector('lam', m)
    test = z3.SolverFor('QF_LRA')
    test.add(sum(lam) == 1, *[v >= 0 for v in lam])
    for subset in combinations(ids, k):
        test.add(2*sum(lam[i] for i in subset)-1 < radius-1)
    for subset in combinations(ids, k//2):
        test.add(sum(lam[i] for i in subset) < radius-1)
    assert test.check() == z3.unsat


def timing(k, j):
    """Search for a better relay directly using all rows of the norm."""
    m = j+1
    ids = range(m)
    budget = max(2*k-m, k//2)
    optimum = Q(m-budget, 2*j)
    assert optimum == min(Q(j-k+1, j), Q(j+1-k//2, 2*j))
    # At the three or more remote sites the scalar offsets after
    # multiplying the specified directions by 3j are 3j and -3.
    s, u = z3.RealVector('s', m), z3.RealVector('u', m)
    h = z3.Real('h')
    solver = z3.SolverFor('QF_LRA')
    solver.add(sum(s) == 0, h >= 0, *[v >= 0 for v in u])

    def distance_test(offsets, time, greater=False):
        rows = [d*(s[l]+offsets[l])+u[l] for l in ids for d in (-1, 1)]
        rows.append(sum(u)/budget)
        if greater:
            return z3.Or([v > time for v in rows])
        return z3.And([v <= time for v in rows])

    # h is an upper bound for the first leg, hence testing a strict
    # improvement with h alone would be too weak. Force exact equality.
    p = [3*j]+[-3]*j
    solver.add(distance_test(p, h))
    solver.add(z3.Or([d*(s[l]+p[l])+u[l] == h for l in ids for d in (-1, 1)]
                     + [sum(u) == h*budget]))
    solver.add(distance_test([0]*m, 3*j+1-h))
    for i in range(1, m):
        offsets = [3*j if i == l else -3 for l in ids]
        solver.add(distance_test(offsets, 6*j+1-h-optimum, greater=True))
    assert solver.check() == z3.unsat, (k, j)
    # Check a matching witness without relying on the linear solver.
    t = [Q(1, 2)] + [Q(budget-1, 2*j)]*j
    arrivals = [row_norm([Q(3*j if i == l else -3) for l in ids], t, budget)
                for i in ids]
    assert arrivals[0]+row_norm([Q(0)]*m, t, budget) == 3*j+1
    assert max(6*j+1-arrivals[0]-v for v in arrivals[1:]) == optimum


def capped():
    n = 0
    for alpha in (Q(1, 7), Q(1, 3), Q(4, 5), Q(1)):
        for t in (Q(0), Q(1, 7), Q(7, 8), Q(1)):
            q = (1-alpha+t*alpha)/(1+alpha)
            if not q:
                continue
            weights = [q, Q(1, 2), Q(1, 2)]
            budget = (1-q)/alpha
            beta = (1-q)/(1+q)
            cap = 1-alpha*budget/(2*max(weights))
            assert 0 < cap < 1 and max(weights) <= budget <= sum(weights)
            assert beta <= alpha and dot(weights, [beta/alpha]*3) == budget

            def rows(s, u, y):
                assert dot(weights, s) == 0
                return ([abs(v)+alpha*w for v, w in zip(s, u, strict=True)]
                        + [dot(weights, u)/budget, max(map(abs, s))/cap+alpha*y, y])

            for i, a in enumerate(weights):
                positive = (cap+max(0, 1-alpha*budget/max(weights)))/2
                assert 0 < positive < cap
                other = -a*positive/(sum(weights)-a)
                s = [positive if l == i else other for l in range(3)]
                u = [(1-positive)/alpha if l == i else 0 for l in range(3)]
                values = rows(s, u, 0)
                assert max(values) == 1 and values.count(1) == 1 and values[i] == 1
            values = rows([cap, -q*cap, -q*cap], [0]*3, 0)
            assert max(values) == values[4] == 1 and values.count(1) == 1
            assert max(rows([0]*3, [beta/alpha]*3, 1)) == 1
            n += 1
    print(f'{n} prescribed roughness and timing pairs, including both endpoints.')


if __name__ == '__main__':
    profiles()
    capped()
    for m in range(3, 10):
        for k in range(2, m):
            real_profiles(k, m)
            if k < m-1:
                timing(k, m-1)
    print('All real profiles for 28 sphere covers and 21 timing configurations passed.')
