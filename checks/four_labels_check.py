"""Exact finite and symbolic checks for FOUR-LABELS.md.

The graph tests compare cover formulas and count classical index supports.
They do not optimize over states or prove the reduction to central blocks.
"""
from itertools import combinations, permutations, product
from math import gcd

import sympy as sp


def pair(k, h, t, symbolic=False):
    """Positive semidefinite slack on the entire solution space of (cells).

    For symbolic t >= 1, certify signs using coefficient lists in t-1.
    Check a rank witness of the linear equations and all denominators too.
    """
    one = sum(k) == 1
    two = sum(h) == 1
    e = sp.eye(2)
    f = sp.Matrix([[t, 1], [1, -t]])
    l, r = sp.symbols('l:4'), sp.symbols('r:4')
    cells = [e[:, k[i]] * e[:, h[i]].T for i in range(4)]

    def matrix(terms):
        return sum((x*y for x, y in zip(terms, cells)), sp.zeros(2))

    m = matrix(l)
    eq = f*m*f-(t**2+1)*matrix(r)
    a = sp.Matrix(list(eq)).jacobian(l+r)
    p = a.rref()[1]
    basis = sp.Matrix.hstack(*a.nullspace())
    free = [i for i in range(8) if i not in p]
    assert basis[free, :] == sp.eye(len(free))

    def weight(bits, i, j):
        return 1 if bits[i] == bits[j] else -int(sum(bits) == 1)

    b = sum(weight(k, i, j)*weight(h, i, j)*(l[i]*l[j]+r[i]*r[j])
            for i, j in combinations(range(4), 2))
    d = sum((-1)**(k[i]+h[i])*l[i]*r[i] for i in range(4))
    slack = (int(one)+int(two))*m.det()-b+d
    q = basis.T * sp.hessian(slack, l+r) * basis/2
    if not symbolic:
        # Exact rational entries. Check the equality clauses as well.
        assert q.is_positive_semidefinite
        if k == h and one or k != h and not (one or two):
            for v in q.nullspace():
                z = m.subs(dict(zip(l+r, basis*v)))
                if k == h or t > 1:
                    assert z == sp.zeros(2)
                else:
                    assert z == z.T and not z.trace()
        return

    x = sp.Symbol('x')

    def nonnegative(expr, strict=False):
        pol = sp.Poly(expr.subs(t, 1+x), x)
        return all(u >= 0 for u in pol.all_coeffs()) and (
            not strict or pol.eval(0) > 0)

    rows = a.T.rref()[1]
    witness = a[list(rows), list(p)].det()
    assert nonnegative(witness, True) or nonnegative(-witness, True)
    for value in basis:
        assert nonnegative(sp.fraction(sp.cancel(value))[1], True)
    assert (a*basis).applyfunc(sp.cancel).is_zero_matrix
    q = q.applyfunc(sp.cancel)
    for length in range(1, q.rows+1):
        for js in combinations(range(q.rows), length):
            minor = sp.cancel(q[list(js), list(js)].det())
            num, den = sp.fraction(minor)
            assert nonnegative(num) and nonnegative(den, True), (k, h, js, minor)


def pairs():
    singleton = (1, 0, 0, 0)
    balanced = (1, 1, 0, 0)
    t = sp.Symbol('t')
    for k, h in ((singleton, singleton), (balanced, balanced),
                 (singleton, (0, 1, 0, 0)), (balanced, (1, 0, 1, 0)),
                 (singleton, balanced), (singleton, (0, 1, 1, 0))):
        pair(k, h, t, True)
    choices = [x for x in product(range(2), repeat=4) if sum(x) in (1, 2)]
    count = 0
    for k, h in product(choices, repeat=2):
        if tuple(1-x for x in k) != h:
            for value in (1, sp.Rational(3, 2)):
                pair(k, h, value)
                count += 1
    print('Six symbolic comparisons and', count, 'ordered-pair equality tests.')


def measurement(p, q, c, maps):
    """Check both orientations and the Bell-state steering ensemble."""
    s = sp.sqrt(1-c*c)
    f, j = sp.Matrix([[c, s], [s, -c]]), sp.Matrix([[0, 1], [-1, 0]])
    n = p[0].rows
    joint = sp.zeros(2*n)
    rho = sp.zeros(n)
    for k, m in maps:
        assert (m.T*m).applyfunc(sp.expand) == sp.eye(2)
        rho += m * m.T
        for flip in (0, 1):
            t = m if not flip else m*j
            w = t[:, 0].col_join(t[:, 1])
            joint += w*w.T/2
            for a, bit in enumerate(k):
                other = 1-bit if not flip else bit
                assert (p[a]*t[:, other]).is_zero_matrix
                assert (q[a]*t*f[:, other]).applyfunc(sp.expand).is_zero_matrix
    rho = rho.applyfunc(sp.expand)
    assert joint.applyfunc(sp.expand) == sp.diag(rho, rho)/2
    assert all((x*rho*y).applyfunc(sp.expand).is_zero_matrix for x, y in zip(p, q))
    return rho/rho.trace()


def constructions():
    for n in range(3, 9):
        e, c = sp.eye(n), 1-sp.Rational(2, n)
        s = sp.sqrt(1-c*c)
        u = sp.ones(n)*sp.Rational(2, n)-e
        p = [e[:, i]*e[:, i].T for i in range(n)]
        q = [u*x*u for x in p]
        maps = [(list(e[:, i]), ((u[:, i]+c*e[:, i])/s).row_join(e[:, i]))
                for i in range(n)]
        rho = measurement(p, q, c, maps)
        assert rho.eigenvals() == {sp.Rational(1, 2): 1, sp.Rational(1, 2*n-2): n-1}

    # Complement recursion for four singleton labels.
    for start in (3, 4):
        r, n = 1, start
        for _ in range(40):
            assert gcd(n, r) == 1 and n > 2*r
            assert n % (n-2*r) == 0
            c = 1-sp.Rational(2*r, n)
            r, n = n-r, 3*n-4*r
            assert 1/(1-sp.Rational(2*r, n)) == 1/c+2

    e = sp.eye(4)
    w = sp.Matrix([[0, 1, 1, 1], [-1, 0, 1, -1],
                   [-1, -1, 0, 1], [-1, 1, -1, 0]])/sp.sqrt(3)
    assert w.T*w == e
    c, s = sp.sqrt(3)/3, sp.sqrt(6)/3
    maps = []
    for i in (1, 2, 3):
        k = [int(a not in (0, i)) for a in range(4)]
        u = sp.diag(*(1-2*b for b in k))
        v = w*u*w.T
        x = (v+u/3)/(2*c*s)
        assert x*x == e and (u*x+x*u).is_zero_matrix
        for a in (0, i):
            maps.append((k, e[:, a].row_join(x[:, a])))
    p = [e[:, a]*e[:, a].T for a in range(4)]
    assert measurement(p, [w*x*w.T for x in p], c, maps) == e/4
    print('Exact Bell ensembles checked for 3 to 8 labels and squared overlap 1/3.')


def characters():
    """All ways to put the two disjoint pairs on four named labels."""
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z, eye = sp.diag(1, -1), sp.eye(2)
    cols = [(1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    for a, b, c, d in permutations(range(4)):
        plus, minus = [], []
        flip = sp.zeros(2)
        for signs in cols:
            u = (signs[a]*(eye+x)+signs[b]*(eye-x))/2
            v = (signs[c]*(eye+y)+signs[d]*(eye-y))/2
            k = -sp.I*(u*v-v*u)/2
            assert k in (z, -z, sp.zeros(2))
            plus.append((k*k+k)/2)
            minus.append((k*k-k)/2)
            flip += u*plus[-1]
        assert sum(plus, sp.zeros(2)) == sum(minus, sp.zeros(2)) == eye
        assert flip*flip.H == eye
        for p, q in zip(plus, minus):
            assert flip*p*flip.H == q and (p*q).is_zero_matrix

    # The 2^l choices of K and two overall signs on GHZ lines.
    for length in range(1, 6):
        choices = tuple(product((0, 1), repeat=length))
        masks = set()
        for orientations in choices:
            h = {}
            for settings in choices:
                t = sum((1-i)*j for i, j in zip(orientations, settings))
                for bits in choices:
                    a = tuple(2*i+j for i, j in zip(settings, bits))
                    h[a] = (-1)**(t+sum(bits))
                    assert h[a] == (-1)**sum(
                        cols[2-i][j] == -1 for i, j in zip(orientations, a))
            assert len(h) == 4**length
            masks.add(tuple(h.values()))
        assert len(masks) == 2**length
    print('All 24 qubit block labelings and signs through five sites checked.')


def subsets(size):
    for subset in range(1 << size):
        yield {i for i in range(size) if subset & 1 << i}


def minimal_tables():
    """Three-valued lists at a site incident to two binary sources.

    Check the force-or-exclude condition, then the triangle of three
    such sites for all deterministic tables, up to renaming the values.
    """
    tables = []
    for t in product(range(3), repeat=4):
        if any(t[i] > max(t[:i], default=-1)+1 for i in range(4)):
            continue
        rows = (set(t[:2]), set(t[2:]))
        cols = (set(t[::2]), set(t[1::2]))
        if all((len(a) >= 2 and len(b) >= 2) or a.isdisjoint(b)
               for a, b in (rows, cols)):
            tables.append(t)
    assert len(tables) > 3
    dist = set()
    for a, b, c in product(tables, repeat=3):
        answers = {(a[2*x+y], b[2*y+z], c[2*z+x]) for x, y, z in product(range(2), repeat=3)}
        assert len(answers) >= 4
        dist.add(len(answers))
    assert min(dist) == 4
    print('Triangle supports checked for', len(tables)**3, 'triples of tables.')


def rooted_cover(n, edges, marked):
    """A marked vertex reaches the root. Include loops in the cover test."""
    best = n+1
    for chosen in subsets(n):
        if len(chosen) >= best or any(not chosen & edge for edge in edges):
            continue
        seen = marked & chosen
        while True:
            extra = set().union(*(e for e in edges if e & seen)) & chosen
            if extra <= seen:
                break
            seen.update(extra)
        if seen == chosen:
            best = len(chosen)
    return best


def components(n, edges):
    groups = [{v} for v in range(n)]
    for edge in edges:
        hits = [g for g in groups if g & edge]
        groups = [g for g in groups if not g & edge]+[set.union(*hits)]
    return groups


def contraction(n, loops):
    """Enumerate graphs of outsider sets, choices of expensive senders
    and all ways sets can touch the original source.
    """
    types = [set(e) for e in combinations(range(n), 2)]
    if loops:
        types += [{i} for i in range(n)]
    count = 0
    for indices in subsets(len(types)):
        edges = [types[i] for i in sorted(indices)]
        if set().union(*edges) != set(range(n)):
            continue
        for marked in subsets(n):
            tau = rooted_cover(n, edges, marked)
            if tau > n:
                continue
            for m in subsets(len(edges)):
                costly = [e for i, e in enumerate(edges) if i in m]
                cheap = [e for i, e in enumerate(edges) if i not in m]
                if len(costly) >= tau:
                    continue
                reach = [g for g in components(n, costly) if g & marked]
                available = set().union(*reach)
                if any(not available & edge for edge in cheap):
                    continue
                # Try to beat the cost t_H by every cover on components.
                for ids in subsets(len(reach)):
                    if len(costly)+len(ids) >= tau:
                        continue
                    covered = set().union(*(reach[i] for i in ids))
                    assert any(not covered & edge for edge in cheap)
                count += 1
    return count


def cones():
    """Two 15-sender examples and all simple base graphs through six vertices."""
    bipartite = [(i, j) for i in range(3) for j in range(3, 6)]
    prism = ([(i, i+3) for i in range(3)]+list(combinations(range(3), 2))
             +list(combinations(range(3, 6), 2)))
    for base, expected, selected in ((bipartite, 27, {0, 1, 2}), (prism, 28, {0, 5})):
        edges = [set(pair) for pair in base]+[{i, 6} for i in range(6)]
        assert sorted(sum(i in e for e in edges) for i in range(7)) == [4]*6+[6]
        assert all(not set(e) <= selected for e in base)
        savings = [sum(i in e for e in edges)+1-rooted_cover(7, edges+[{i}], {i})
                   for i in range(7)]
        assert 30-max(savings) == expected == 30-len(selected)

    tested = 0
    for p in range(2, 7):
        choices = list(combinations(range(p), 2))
        incident = [sum(1 << j for j, pair in enumerate(choices) if i in pair)
                    for i in range(p)]
        covers = set()
        for selected in subsets(p):
            mask = 0
            for i in selected:
                mask |= incident[i]
            covers.add((len(selected), mask))
        covers = sorted(covers)

        # Independence by the include-or-skip recursion, using a vertex
        # of the graph. Test every possible root after adding the apex.
        def alpha(vs):
            if not vs:
                return 0
            x = vs & -vs
            return max(alpha(vs-x), 1+alpha((vs-x) & ~adj[x.bit_length()-1]))

        for base in range(1 << len(choices)):
            if p+base.bit_count() < 3:
                continue
            adj = [0]*p
            for j, (a, b) in enumerate(choices):
                if base & (1 << j):
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
            a = alpha((1 << p)-1)
            t = next(k for k, mask in covers if mask & base == base)
            assert p-t == a
            # A cover containing the apex needs 1+t vertices. Without
            # the apex it needs all p, even if the base is disconnected.
            assert all(1+row.bit_count()+1-min(1+t, p) <= a for row in adj)
            tested += 1
    print('Checked', tested, 'cones, including the 27- and 28-bit examples.')


def graphs():
    tested = 0
    for n in range(3, 6):
        choices = list(combinations(range(n), 2))
        for s in subsets(len(choices)):
            edges = [set(choices[i]) for i in s]
            if len(edges) < 3 or len(components(n, edges)) != 1:
                continue
            sources = [sum(1 << j for j, e in enumerate(edges) if i in e)
                       for i in range(n)]
            full = (1 << len(edges))-1
            # Connected joining orders (independent of the cover search).
            table = {full: 0}

            def added(mask):
                if mask not in table:
                    table[mask] = 1+min(added(mask | t) for t in sources
                                         if mask & t and t & ~mask)
                return table[mask]

            savings = []
            for i, h in enumerate(sources):
                c = rooted_cover(n, edges+[{i}], {i})
                assert added(h) == c-1
                savings.append((h.bit_count(), h.bit_count()+1-c))
            assert max(savings)[1] == max(value for degree, value in savings)
            tested += 1
    assert tested == 1+38+728
    print('Rooted formula checked on', tested, 'connected simple graphs.')

    # Two 12-vertex cubic graphs, with the new apex excluded from this list.
    for blocks, size, expected in ((3, 4, 57), (2, 6, 54)):
        edges = [{x+b*size, y+b*size} for b in range(blocks)
                 for x, y in combinations(range(size), 2)
                 if size == 4 or x < 3 <= y]
        assert all(sum(i in e for e in edges) == 3 for i in range(12))
        tau = rooted_cover(12, edges, set(range(12)))
        assert 48+tau == expected
        assert 12-tau >= 3
    count = contraction(3, True)+contraction(4, False)
    print('Checked', count, 'nontrivial rooted contraction bounds and two cones.')


if __name__ == '__main__':
    pairs()
    constructions()
    characters()
    minimal_tables()
    graphs()
    cones()
