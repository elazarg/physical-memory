"""Finite tests for BIT-COST.md. Slots at one position may be stacked.

Enumerate restricted site menus, test lower-bound counting and reconstruct
the actual binary codes. Separately test the norm geometry with rational
data and the polynomial construction by exact linear feasibility.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

import z3

if __package__:
    from .private_bits_check import at_site, dot, reduce_rows
else:
    from private_bits_check import at_site, dot, reduce_rows


def prefix(k):
    return (1 << k) - 1


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def audiences(n):
    return {prefix(k) ^ (1 << j) for k in range(2, n+1) for j in range(k)}


def budget(n, sites):
    blocks = min(sites-n+1, n-1)
    q, a = divmod(n, blocks)
    return comb(n, 2) + blocks*comb(q, 2) + a*q


def weighted_budget(weights, optional):
    """Minima with 1 to n-1 additional sites, using the union recurrence."""
    n = len(weights)
    states = {(0, 0): (n-1)*weights[-1]}
    best = None
    for _ in range(n-1):
        nxt = {}
        for (k, union), cost in states.items():
            for a in optional:
                size = a.bit_count()
                if size < k or a | union == union:
                    continue
                new = a | union
                assert new & ~prefix(size+1) == 0
                assert size <= new.bit_count() <= size+1
                value = cost + size*sum(weights[i] for i in indices(a & ~union))
                state = (size, new)
                nxt[state] = min(nxt.get(state, value), value)
                if new == prefix(n-1) and (best is None or value < best):
                    best = value
        yield best
        states = nxt


def check_weighted():
    """Compare the recurrence with exhaustive choice of the added sites."""
    cases = 0
    for n in range(2, 6):
        proper = audiences(n-1)
        prefixes = [prefix(j) for j in range(1, n)]
        required = proper.difference(prefixes)
        for mask in range(1 << (n-1)):
            options = required.union(prefixes[i] for i in indices(mask))
            menus = {}
            for k in range(1, n):
                for extra in combinations(options, k):
                    sizes = tuple(min((a.bit_count() for a in extra if a >> i & 1),
                                      default=n) for i in range(n-1))
                    if n not in sizes:
                        menus.setdefault(sizes+(n-1,), k)
            for w in product((1, 3), repeat=n):
                best = [None]*(n-1)
                for sizes, k in menus.items():
                    cost = sum(d*weight for d, weight in zip(sizes, w, strict=True))
                    for s in range(k-1, n-1):
                        if best[s] is None or cost < best[s]:
                            best[s] = cost
                assert list(weighted_budget(w, options)) == best, (options, w)
                cases += 1
    print(f'{cases} weighted site tradeoffs through n=5, including missing prefixes.')


def truncated_cube():
    """Intersect three facet planes and certify the fractional cover."""
    # A vertex fixes all three coordinates, or two and the sum = +/-2.
    # Thus all coordinates must be integral.
    facets = {(i, sign): Q(0) for i in range(4) for sign in (-1, 1)}
    costs = []
    for p in product((-1, 0, 1), repeat=3):
        if abs(sum(p)) > 2:
            continue
        values = (*p, Q(sum(p), 2))
        active = [(i, v) for i, v in enumerate(values) if abs(v) == 1]
        if len(active) < 3:
            continue
        assert len(active) == 3
        mass = Q(1, 3) if abs(sum(p)) == 2 else Q(1, 9)
        costs.append(mass)
        for face in active:
            facets[face] += mass
    assert len(costs) == 12 and set(facets.values()) == {1}
    assert sum(costs) == Q(len(facets), 3) == Q(8, 3)
    print('Truncated cube with 12 vertices, 8 facets, fractional cost 8/3.')


def verify_code(n, menu, sizes, weights):
    """Compute dimensions of the input information in every projection."""
    first = [sum(weights[:i]) for i in range(n)]
    total = sum(weights)
    fresh = total
    slots = []
    for i in range(n):
        seen = [s for s in menu if s >> i & 1]
        small = min(seen, key=int.bit_count)
        witnesses = [small]
        for j in indices(small ^ (1 << i)):
            witnesses.append(next(s for s in seen if not (s >> j & 1)))
        assert len(witnesses) == sizes[i]
        for k in range(first[i], first[i]+weights[i]):
            bit = 1 << k
            for s in witnesses[1:]:
                slots.append((s, 1 << fresh))
                bit ^= 1 << fresh
                fresh += 1
            slots.append((small, bit))
    cost = sum(a*b for a, b in zip(sizes, weights, strict=True))
    assert len(slots) == fresh == cost
    assert len(reduce_rows(row for _, row in slots)) == fresh
    for i in range(n):
        basis = reduce_rows(row for s, row in slots if s >> i & 1)
        assert {j: row for j, row in basis.items() if j < total} == {
            k: 1 << k for k in range(first[i], first[i]+weights[i])}


def all_menus():
    cases = codes = 0
    for n in range(2, 7):
        # Reader n must omit every earlier reader somewhere.
        fixed = [prefix(n) ^ (1 << j) for j in range(n-1)]
        optional = sorted(audiences(n).difference(fixed))
        for allow_last_prefix in (False, True):
            best = {}
            for extra in range(1, n):
                # Non-record-setting larger menus are also checked below.
                best[n-1+extra] = n*n
            for subset in range(1 << len(optional)):
                if not allow_last_prefix and subset & (1 << optional.index(prefix(n-1))):
                    continue
                menu = fixed + [optional[i] for i in indices(subset)]
                union = 0
                for a in menu[len(fixed):]:
                    union |= a
                if union != prefix(n-1):
                    continue
                cases += int(allow_last_prefix)
                d = [min(a.bit_count() for a in menu if a >> i & 1) for i in range(n)]
                # T_j comprises the other readers with d_i+1 >= j (one-based).
                times = [0]*n
                for j in range(n):
                    targets = sum(1 << i for i in range(n) if i != j and d[i] >= j)
                    for i in indices(targets):
                        times[i] += 1
                    # Columns can be kept in every earlier record.
                    for a in menu:
                        if a & targets and not a >> j & 1:
                            assert a & prefix(j) == prefix(j)
                assert times == d
                if n <= 5 and allow_last_prefix:
                    verify_code(n, menu, d, [1+(2*i+n) % 3 for i in range(n)])
                    codes += 1
                cost = sum(d)
                assert cost >= budget(n, len(menu))
                if len(menu) in best:
                    best[len(menu)] = min(best[len(menu)], cost)
            for sites, cost in best.items():
                if sites == n and not allow_last_prefix:
                    assert cost == n*n
                else:
                    assert cost == budget(n, sites), (n, sites, cost, allow_last_prefix)
    print(f'{cases} feasible menus through n=6, {codes} weighted binary codes through n=5.')


def balanced(n, ell):
    """Build an optimal menu without prefix n-1 whenever ell >= 2."""
    q, a = divmod(n, ell)
    lengths = [q+int(j < a) for j in range(ell)]
    assert lengths[0] >= 2
    used = {prefix(n) ^ (1 << j) for j in range(n-1)}
    if ell == 1:
        used.add(prefix(n-1))
    else:
        stop = lengths[0]-1
        used.add(prefix(stop+1) ^ 1)
        for width in lengths[1:]:
            stop += width
            used.add(prefix(stop) ^ 2)
    assert len(used) == n-1+ell
    assert all(any(s >> i & 1 and not s >> j & 1 for s in used)
               for i in range(n) for j in range(n) if i != j)
    d = [min(s.bit_count() for s in used if s >> i & 1) for i in range(n)]
    assert sum(d) == budget(n, len(used))
    if n <= 11:
        verify_code(n, sorted(used), d, [1]*n)


def unit(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def rational_layout(n):
    """Check every required audience on the plane using actual path lengths."""
    eps = Q(1, 256*n*n)
    vectors = [unit(Q(i, n)) for i in range(1, n)]
    for u, v in combinations(vectors, 2):
        delta = difference(u, v)
        assert dot(delta, delta) > 32*eps  # disjoint Euclidean patches
    radii = [(eps/8)**i for i in range(n-1)] + [Q(0)]
    readers = [(tuple(r*x for x in v), 4+(1-eps)*r)
               for r, v in zip(radii, vectors+[(0, 0)], strict=True)]
    for b, t in readers:
        assert t*t > dot(b, b)
    for (b, t), (c, s) in combinations(readers, 2):
        assert dot(difference(b, c), difference(b, c)) > (t-s)**2
    actual = set()
    for skip in range(n):
        u = (Q(1), Q(0)) if skip == n-1 else tuple(-x for x in vectors[skip])
        levels = [2*(t-dot(b, u))/(t*t-dot(b, b)) for b, t in readers]
        order = sorted(range(n), key=levels.__getitem__)
        assert order == [i for i in range(n) if i != skip]+[skip]
        for k in range(1, n):
            lo, hi = levels[order[k-1]], levels[order[k]]
            assert lo < hi
            heard = at_site(readers, u, (lo+hi)/2, set(order[:k]))
            actual.add(sum(1 << i for i in heard))
    assert actual == audiences(n)


def polynomial_block(r):
    """All small choices of supporting signs and all-real bad witnesses."""
    marks = [Q(i, 4*(r+1)) for i in range(-r, r+1)]
    grid = [Q(i, 12*(r+1)) for i in range(-3*r-1, 3*r+2)]
    assert all(t in grid for t in marks)
    for chosen in combinations(marks, r):
        bound = 2 + prod(t*t for t in chosen)
        for x in grid:
            value = bound - prod((x-t)**2 for t in chosen)
            assert value > 0 and (value == bound) == (x in chosen)
    # All support polynomials of degree <= 2r normalized to maximum 1.
    coeff = z3.RealVector('a', 2*r)
    solver = z3.SolverFor('QF_LRA')
    values = {}
    for x in grid:
        value = sum(a*x**(i+1) for i, a in enumerate(coeff)) - 2*coeff[-1]
        solver.add(value <= 1, value >= -1)
        values[x] = value
    for chosen in combinations(marks, r+1):
        solver.push()
        solver.add(*(values[t] == 1 for t in chosen))
        assert solver.check() == z3.unsat
        solver.pop()
    return comb(len(marks), r+1)


if __name__ == '__main__':
    all_menus()
    check_weighted()
    truncated_cube()
    for n in range(2, 35):
        for ell in range(1, n):
            balanced(n, ell)
        if n <= 14:
            rational_layout(n)
    assert [budget(8, s) for s in range(8, 15)] == [56, 40, 35, 32, 31, 30, 29]
    print('Balanced menus through n=34 and exact Euclidean audiences through n=14.')
    tests = sum(polynomial_block(r) for r in range(1, 5))
    print(f'{tests} impossible joint maxima tested on finite symmetric moment blocks.')
