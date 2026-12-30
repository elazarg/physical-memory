"""Small exact examples for PRIVATE-SWITCHES.md.

Integer signs in the two-source example and exact sixth roots of unity
for an alphabet with two different prime divisors. These finite tests do
not certify lower bounds on arbitrary measurements.
"""
from itertools import combinations, product

import numpy as np


def subsets(n):
    return [tuple(i for i in range(n) if mask >> i & 1)
            for mask in range(1 << n)]


def bit(x, i):
    return (x >> i) & 1


def dot(x, y):
    return (x & y).bit_count() % 2


def apply(rows, v):
    return sum(dot(w, v) << i for i, w in enumerate(rows))


def select(v, group):
    return sum(bit(v, j) << i for i, j in enumerate(group))


def graph_test():
    # A one-letter block per site makes the available phase stack
    # nonzero exactly when one of its entries can carry a phase.
    total = 0
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for picked in subsets(len(edges)):
            family = [edges[i] for i in picked]
            if len(set().union(*family)) < n:
                continue
            total += 1
            triangles = [t for t in combinations(range(n), 3)
                         if all(e in family for e in combinations(t, 2))]
            for i in range(n):
                coupled = [j for j in range(n) if i != j and
                           tuple(sorted((i, j))) not in family]
                rank = min([1]+[int(any(v in coupled for v in edge))
                                for edge in family if i not in edge])
                assert 3-rank == 2+int(any(i in t for t in triangles))
    return total


def five(expanded):
    # H = 124,134,235. Letters at the input are three bits per block.
    groups = [(0, 1, 2), (3, 4)]
    active = [(0, 1, 3), (0, 2, 3), (1, 2, 4)]
    m = [1, 2, 3, 4, 4]
    # First columns are the local code, appended columns couple 1 and 5.
    columns = [5, 6, 24]+([1, 16] if expanded else [])
    links = [(3, 4)]+([(0, 4)] if expanded else [])

    def phase(a):
        return sum(bit(a, i)*bit(a, j) for i, j in links) % 2

    def transpose(a):
        return apply([5, 6, 24], a)

    def shift(t):
        w = 0
        for i, row in enumerate(columns):
            if bit(t, i):
                w ^= row
        return w

    # Orthogonal sign vectors in the reference X basis. Directly form
    # the ensemble average, before and after reshaping at source cuts.
    nt = 1 << len(columns)
    shifts = [shift(t) for t in range(nt)]
    assert len(set(shifts)) == nt
    psi = np.zeros((8*nt, 256), dtype=np.int32)
    for p, t in product(range(8), range(nt)):
        for a in range(32):
            psi[p*nt+t, (p ^ transpose(a))*32+a] = (-1)**(phase(a)+dot(shifts[t], a))
    assert np.array_equal(psi @ psi.T, 32*np.eye(8*nt, dtype=np.int32))
    # A group density has equal weights on the fibers of its transpose.
    pieces = []
    for group in groups:
        mask = sum(1 << j for j in group)
        entries = [a for a in range(32) if a & mask == a]
        group_columns = [v for v in columns if v & mask]
        assert all(v & mask == v for v in group_columns)
        r = np.array([[int(apply(group_columns, a ^ b) == 0)*(-1)**(phase(a)+phase(b))
                       for b in entries] for a in entries], dtype=np.int32)
        assert np.array_equal(r @ r, r*(len(entries) >> len(group_columns)))
        pieces.append(r)
    expected = np.kron(np.eye(8, dtype=np.int32), np.kron(pieces[1], pieces[0]))
    assert np.array_equal(psi.T @ psi, nt*expected)

    # Each conditional projection is an exact vector in X coordinates.
    # In a switched setting the amplitudes are the character of the
    # standard answer z, up to one common sign.
    effects = psi.reshape(8*nt, 8, 32)
    angles = []
    for selected in [(), *active]:
        for i, j in links:
            assert not (i in selected and j in selected)
        if selected:
            inverse = {select(apply(m, z), selected): z for z in range(8)}
            assert len(inverse) == 8
        mask = sum(1 << j for j in selected)
        transforms = np.array([
            [int((w ^ a) & ~mask == 0)*(-1)**dot(w & mask, a)
             for w in range(32)] for a in range(32)], dtype=np.int32)

        def decode(p, s, w):
            if not selected:
                return p ^ transpose(w)
            correction = s ^ w
            for i, j in links:
                correction ^= bit(w, j) << i
                correction ^= bit(w, i) << j
            return inverse[select(correction, selected)]

        # Test the common right inverse in each setting.
        assert all(decode(z, apply(m, z), 0) == z for z in range(8))
        projected = effects @ transforms
        angles.append([decode(0, 0, 1 << i) for i in range(5)])
        for p, t in product(range(8), range(nt)):
            answers = [decode(p, shifts[t], w) for w in range(32)]
            if selected:
                want = np.array([[(-1)**dot(z, x) for z in answers] for x in range(8)])
            else:
                want = np.eye(8, dtype=np.int32)[:, answers]
            actual = projected[p*nt+t]
            signs = actual[0] if selected else actual[answers, np.arange(32)]
            assert np.all(abs(signs) == 1)
            assert np.array_equal(actual, want*signs)

    # Search for a single set of pad columns at each lab that works
    # regardless of the other inputs. Price only bits actually needed.
    def pad_length(values):
        for length in range(4):
            for pads in combinations(range(1, 8), length):
                if all(len({apply([v, *pads], x) for x in range(8)}) == 8
                       for v in values):
                    return length
        raise AssertionError('no completion')
    words = [1+pad_length(v) for v in zip(*angles)]
    # The explicit columns printed in the example.
    table = [[2, 5] if expanded else [1, 2, 4],
             [1, 2, 4], [1, 2, 4], [1, 2], [1, 2]]
    for row in angles:
        for pads, coeff in zip(table, row):
            assert len({apply([coeff, *pads], x) for x in range(8)}) == 8
    assert words == ([3, 4, 4, 3, 3] if expanded else [4, 4, 4, 3, 3])
    assert 3+len(columns)+2*words[0] == 14
    return [3+len(columns), *words]


def six():
    # A single source, two controllers who switch separately. m_1=m_2=d=1.
    # The phase exponent is a*b mod 6. Check the Fourier sum on each
    # branch in Z[zeta_6], with basis 1,zeta_6 and zeta_6^2=zeta_6-1.
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for p, t, off, switched in product(range(6), repeat=4):
        # By symmetry either laboratory may be the switched one.
        result = (switched-t-off) % 6
        for z in range(6):
            value = [0, 0]
            for a in range(6):
                power = (t*(a+off)+a*off + z*(p+a+off)-a*switched) % 6
                for i, x in enumerate(roots[power]):
                    value[i] += x
            x, y = value
            assert x*x+x*y+y*y == (36 if z == result else 0)


if __name__ == '__main__':
    print(f'{graph_test()} graphs with no isolated vertices through five vertices')
    print('Two sources, all sign projections, input and five controller lengths')
    print(five(False), five(True))
    six()
    print('All character sums on the cyclic group of order six')
