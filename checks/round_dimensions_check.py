"""Exact sign and rank checks for ROUND-DIMENSIONS.md."""
from fractions import Fraction as F
from itertools import combinations, product

from sympy import Matrix, Rational, diag, eye, simplify, sqrt, zeros

from static_check import check as check_wrap, meet
from round_check import LABELS, comparisons


def relation(n, hits):
    """Exactly the extra single comparisons that must be forbidden."""
    marks = range(n)
    up = [{j for a, j in hits if i == a} for i in marks]
    down = [{j for j, a in hits if i == a} for i in marks]
    assert all(i not in up[i] for i in marks)
    assert all(up[j] <= up[i] for i, j in hits)
    covers = {(i, j) for i, j in hits if not up[i] & down[j]}
    critical = {(i, j) for i in marks for j in marks
                if i != j and i not in up[j] and j not in up[i]
                and down[i] <= down[j] and up[j] <= up[i]}
    return covers, critical


def budget(n, hits):
    covers, critical = relation(n, hits)
    sources = {i for i, _ in covers}
    helpers = {i for i, _ in critical}
    total = len(covers) + len(critical) + len(sources) + 2*len(helpers)
    print(f'{n} marks: {len(hits)} comparable, {len(covers)} covers, '
          f'{len(critical)} critical, {len(sources)} senders, '
          f'{len(helpers)} helpers, {total} operations')
    return total


def triangle():
    u, v, w = (F(-4, 5), F(2, 5)), (F(-1, 5), F(3, 5)), (F(0), F(0))
    rows = [(t, *p) for p in (u, v, w) for t in (-1, 1)]
    for p, q in combinations((u, v, w), 2):
        rows += meet(p, q)
    assert rows[-1] == (0, -1, 0)
    check_wrap(rows, 11, 5, 24)
    points = dict(zip('123456abcdef', map(Matrix, rows)))
    # Spatial coordinates in units of one fifth.
    assert [tuple(5*t for t in points[i][1:]) for i in 'abcdef'] == [
        (-4, 7), (-1, -2), (0, 5), (-4, -3), (4, 3), (-5, 0)]
    return points


ETA = diag(1, -1, -1)
ORDER = '1a2b34cd56ef'


def interval(p):
    return p.dot(ETA*p)


def contacts(points):
    pairs = [(i, j) for i in '123456' for j in 'abcdef'
             if interval(points[i]-points[j]) == 0]
    assert len(pairs) == 24 and pairs[-1] == ('6', 'f')
    return pairs


def jet(points, pairs):
    """Differentiate all flat contacts and evaluate the first two curvature terms."""
    boost = Matrix([[5, 3, 0], [3, 5, 0], [0, 0, 4]])/4
    assert boost.T*ETA*boost == ETA
    jac = zeros(24, 36)
    values = zeros(24, 3)
    for i, (x, y) in enumerate(pairs):
        a, b = 3*ORDER.index(x), 3*ORDER.index(y)
        p, q = boost*points[x], boost*points[y]
        jac[i, a:a+3] = 2*(p-q).T*ETA
        jac[i, b:b+3] = 2*(q-p).T*ETA
        values[i, :] = (p[1]*q[2]-p[2]*q[1])**2 * Matrix(
            [[Rational(1, 3), (p[1]+q[1])/12, (p[2]+q[2])/12]])
    stress, = jac.T.nullspace()
    stress /= stress[-1]
    assert list(4*stress) == [2, 4, -3, -3, -2, -4, 3, 3, -2, -4, 2, 4,
                              2, 4, -2, -4, 3, 3, -2, -4, -3, -3, 2, 4]
    assert stress.T*values == Matrix([[0, 0, Rational(9, 40)]])
    assert jac[:23, :].rank() == 23
    shift = Matrix([0]*18+[-1, -1, 0, 0, 1, 0])
    assert (stress.T*shift)[0] == 2
    print('Surface: rank 23. Weighted coefficients 0, 0, 9/40. Cost of three shifts 2.')


def surface():
    points = triangle()
    pairs = contacts(points)
    jet(points, pairs)
    # Delete the four comparisons of 5,6 with e,f from the contact list.
    keep = {frozenset(p) for p in pairs if not (p[0] in '56' and p[1] in 'ef')}
    previous = {a: [b for b in ORDER[:ORDER.index(a)] if {a, b} in keep] for a in ORDER}
    assert list(previous.values()) == [[], ['1'], ['a'], ['1', '2'], ['a', 'b'], ['a', 'b'],
                                       ['1', '2'], ['1', '2'], ['c', 'd'], ['c', 'd'],
                                       ['3', '4'], ['3', '4']]
    # Powers of a small positive parameter, decreasing in exponent in table order.
    copies = []
    for j, name in enumerate(ORDER):
        p = points[name]
        against = previous[name]
        if not against:
            copies.append((name, (), p, zeros(3, 1), 12-j))
            continue
        a = Matrix.vstack(*[2*(p-points[b]).T*ETA for b in against])
        assert a.rank() == len(against)
        z = next(z for z in a.nullspace() if interval(z) < 0) if len(against) == 2 else None
        for index, signs in enumerate(product((-1, 1), repeat=len(against))):
            v = Matrix(signs)
            if len(against) == 1:
                delta = Matrix([0, 0, 0])
                k = 1 if a[0, 1] else 2
                delta[k] = signs[0]/a[0, k]
            else:
                delta = a.T*(a*a.T).inv()*v + 100*index*z
            assert a*delta == v
            copies.append((name, signs, p, delta, 12-j))

    n = len(copies)
    assert n == 41
    hits = set()
    for i, j in combinations(range(n), 2):
        u, _, p, dp, l = copies[i]
        v, signs, q, dq, k = copies[j]
        if u == v:
            assert l == k and interval(dp-dq) < 0
            continue
        assert k < l
        if {u, v} in keep:
            gap = 2*(q-p).dot(ETA*dq)
            assert gap == signs[previous[v].index(u)]
        elif interval(q-p) == 0:
            assert u in '56' and v in 'ef'
            gap = 1 if u == '6' else -1
        else:
            gap = interval(q-p)
        assert gap != 0
        if gap > 0:
            assert p[0] != q[0]
            hits.add((i, j) if p[0] < q[0] else (j, i))

    # A common unrelated event for every comparable pair used by the rank argument.
    for i, j in hits:
        if copies[i][0].isalpha() != copies[j][0].isalpha():
            assert any(k not in (i, j) and all((a, b) not in hits and (b, a) not in hits
                                               for a, b in [(i, k), (j, k)]) for k in range(n))
    return budget(n, hits)


def square(d):
    """Balance the two lists. Use the round test's names when d=3."""
    s = (d+3)//2
    r = d+3-s
    x = [f'x{i+1}' for i in range(r+1)]
    y = [f'y{j+1}' for j in range(s+1)]
    rows = [a for i in range(s) for a in (x[i], y[i])] + x[s:r]+[x[r], y[s]]
    labels = []
    partners = {}
    for i, a in enumerate(rows):
        prev = [b for b in rows[:i] if b[0] != a[0] and b != x[r]]
        partners[a] = prev
        for signs in product((-1, 1), repeat=len(prev)):
            if a in (x[r], y[s]) and max(signs) < 0:
                continue
            if a == y[s] and signs == (1,)+(-1,)*(r-1):
                continue
            labels.append((a, signs))
    n = len(labels)
    assert n == (5 if r == s else 7)*2**s - 6
    hits = set()
    for i, j in combinations(range(n), 2):
        a, b = labels[i][0], labels[j][0]
        if a in partners[b] and labels[j][1][partners[b].index(a)] == 1:
            hits.add((i, j) if a[0] == 'x' else (j, i))
    sources = {i for i, (a, _) in enumerate(labels) if a[0] == 'x'}
    targets = set(range(n)) - sources
    assert all(i in sources and j in targets for i, j in hits)
    assert all(any((i, j) not in hits for i in sources) for j in targets)
    if d == 3:
        omitted = ('y4', (1, -1, -1))
        assert labels == [label for label in LABELS if label != omitted]
        assert hits == {(labels.index(LABELS[i]), labels.index(LABELS[j])) for i, j in comparisons()
                        if LABELS[i] != omitted and LABELS[j] != omitted}
    return budget(n, hits)


def gradients(d):
    s = (d+3)//2
    r = d+3-s
    e = [eye(d)[:, i] for i in range(d)]
    x = [Matrix([0, *p]) for p in [-e[0], e[0], e[1], *e[3:r], -e[1]]]
    y = [Matrix([sqrt(1+p.dot(p)), *p]) for p in [-e[2], 0*e[2], e[2], *e[r:], 2*e[2]]]
    assert len(x) == r+1 and len(y) == s+1
    eta = diag(1, *([-1]*d))

    def gap(p, q):
        return simplify((p-q).dot(eta*(p-q)))

    for side in [x, y]:
        assert all(gap(p, q) < 0 for p, q in combinations(side, 2))
    assert all(gap(p, q) == 0 for p in x for q in y)
    for side, other in [(x, y), (y, x)]:
        for p in side:
            assert Matrix.hstack(*[q-p for q in other[:-1]]).rank() == len(other)-1
    assert min(x+y, key=lambda p: p[0]+p[1]) == x[0]
    assert max(x+y, key=lambda p: p[0]+p[1]) == y[-1]
    z = e[0]+e[1]+sum(e[3:r], zeros(d, 1))
    b = Rational(1, 100)
    moved = Matrix([sqrt(5-2*b+(r-1)*b**2), *(2*e[2]+b*z)])
    assert [gap(p, moved) for p in x] == [-4*b]+[0]*(r-1)+[-4*b]


if __name__ == '__main__':
    assert surface() == 606
    for dim in range(3, 10):
        gradients(dim)
        cost = square(dim)
        if dim == 3:
            assert cost == 432
