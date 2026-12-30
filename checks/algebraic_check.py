"""Exact resource certificates and a numerical circuit test for ALGEBRAIC.md."""
from collections import Counter
from itertools import permutations, product

import numpy as np
import sympy as sp


def cubic():
    """Check (2), then build the two full arrays in the cubic number field.

    Factor off a positive row scale from X and cs Y. The column product
    needs the squared scales, which are in the field. The row product
    vanishes before scaling. All reductions are exact.
    """
    z, w = sp.symbols('z w')
    h = 148*z**3 - 130*z**2 + 32*z - 1
    assert sp.Poly(h, z, modulus=3).is_irreducible
    assert sp.discriminant(h, z) < 0
    assert h.subs(z, sp.Rational(1, 30)) < 0 < h.subs(z, sp.Rational(1, 25))
    r0 = sp.Matrix([[1, 1, 0], [1, 1, 0], [0, 0, 0]]) / 4
    r1 = sp.Matrix([[1, 0, 0], [0, 1, 1], [0, 1, 1]]) / 2
    a = (1-w)*r0 + w*r1
    f = sp.expand(16*(a-z*sp.eye(3)).det())
    assert sp.expand(sp.discriminant(f, w)-32*z**2*(2*z-1)*h) == 0
    # On (1/30,1/25) this weight is strictly between 0 and 1.
    weight = (296*z**2 - 124*z + 18) / 29
    assert 124 < 18*25 and 296 < (29-18)*25**2

    def reduce(p):
        return sp.rem(sp.expand(p), h, z, domain=sp.QQ)

    for g in (f, sp.diff(f, w)):
        assert reduce(g.subs(w, weight)) == 0
    m = (a-z*sp.eye(3)).subs(w, weight)
    v = m.row(0).cross(m.row(1)).T.applyfunc(reduce)
    assert v[0] != 0 and all(reduce(p) == 0 for p in m*v)
    assert all(reduce(v.dot((r-z*sp.eye(3))*v)) == 0 for r in (r0, r1))

    # On the four-coordinate extension, rows are basis vectors with
    # their square roots suppressed. Record twice each eigenvalue.
    bases = (
        (([1, 1, 0, 0], 1), ([1, -1, 0, 0], 0),
         ([0, 0, 1, 1], 0), ([0, 0, 1, -1], 0)),
        (([1, 0, 0, 1], 1), ([1, 0, 0, -1], 1),
         ([0, 1, 1, 0], 2), ([0, 1, -1, 0], 0)),
    )
    for basis, r, last in zip(bases, (r0, r1), (0, sp.Rational(1, 2))):
        b = sp.Matrix([e for e, _ in basis])
        diag = sp.diag(*[d for _, d in basis])
        assert b*b.T == 2*sp.eye(4)
        assert b.T*diag*b == 4*sp.diag(r, last)

    # Use the power basis 1,z,z^2 to multiply the arrays without any
    # algebraic approximations. Clear a common scalar from v.
    entries = [sp.Poly(p, z) for p in v] + [sp.Poly(0, z)]
    den = sp.ilcm(*[q.q for p in entries for q in p.all_coeffs()])
    coef = np.array([[int(den*p.nth(j)) for p in entries] for j in range(3)],
                    dtype=object)
    x = np.zeros((3, 16, 32), dtype=object)
    mask = np.zeros((16, 32), dtype=int)
    for col, (t, k, shift) in enumerate(product(range(4), range(4), range(2))):
        # Apply translation and character to v, then use the paired basis.
        signed = coef[:, [i ^ t for i in range(4)]] * [
            (-1)**((i & k).bit_count()) for i in range(4)]
        for group, basis in enumerate(bases):
            for i, (e, _) in enumerate(basis):
                # Pull the basis vector back through the signed permutation.
                # Both x and the coordinate projection Q are conjugated.
                pull = [e[a ^ t]*(-1)**(((a ^ t) & k).bit_count()) for a in range(4)]
                d, = [d for f, d in basis if abs(np.dot(pull, f)) == 2]
                for copy in range(2):
                    row = 8*group+4*copy+i
                    x[:, row, col] = signed @ e
                    mask[row, col] = int((copy ^ shift) < d)

    # In each position cs Y = (mask - z) X, including all zero entries.
    y = np.zeros((4, 16, 32), dtype=object)
    y[:3] += x*mask
    y[1:] -= x
    assert np.any(x != 0) and np.any(y != 0) and set(mask.ravel()) == {0, 1}
    # For every monomial in the matrix product record its remainder.
    for col_product in (False, True):
        size = 32 if col_product else 16
        result = np.zeros((3, size, size), dtype=object)
        blocks = [(slice(0, 8), 1-weight), (slice(8, 16), weight)]
        for rows, scale in blocks if col_product else [(None, 1)]:
            for d in range(6):
                total = np.zeros((size, size), dtype=object)
                for i in range(3):
                    if 0 <= d-i < 4:
                        l, r = x[i], y[d-i]
                        total += l[rows].T @ r[rows] if col_product else l @ r.T
                p = sp.Poly(reduce(z**d*scale), z)
                for j in range(3):
                    result[j] += p.nth(j) * total
        assert not np.any(result != 0)
    print('Cubic probability, two non-real conjugates. Both 16 x 32 resource products vanish exactly.')


def rounded(a, b, height=32):
    """Balanced entries in [0, height]. All masses scaled by b."""
    assert 8*a >= b and 8*(b-a) >= b
    k = b.bit_length()-1
    v = [2**i for i in range(k)] + [b+1-2**k]
    beta = [(v[-1] >> i) & 1 for i in range(k-1)] + [v[-1] >> (k-1)]
    assert sum(v) == b and max(beta) <= 2
    # Coefficients of the orthogonal rows, with denominator b.
    z = [0]*(k-1) + [a*height]
    for i in range(k-1, 0, -1):
        z[i-1] = (2*z[i] if i < k-1 else 0) - a*height - z[-1]*beta[i]
    ends = sorted({0, b, *(t % b for t in z)})
    rows, weights = [], []
    for t, end in zip(ends, ends[1:]):
        c = [d//b + int(t < d % b) for d in z]
        row = [-u*c[-1] for u in beta] + [c[-1]]
        row[0] += a*height
        for i in range(k-1):
            row[i] += 2*c[i]
            row[i+1] -= c[i]
        assert min(row) >= 0 and max(row) <= height
        assert sum(x*y for x, y in zip(row, v)) == a*height
        rows.append(row)
        weights.append(end-t)
    assert len(rows) <= k+1 and sum(weights) == b
    for col in zip(*rows):
        assert sum(x*y for x, y in zip(col, weights)) == a*height
    return np.array(rows), weights, v


def balance():
    """Integer rounding, binary cyclic blocks and common refinements."""
    examples = [(a, b) for b in range(2, 65) for a in range(1, b)
                if b <= 8*a <= 7*b]
    examples += [(b//3+7, b) for b in (2**89-1, 10**50+151, 2**255)]
    for a, b in examples:
        rounded(a, b)

    # Three individual binary matrices with different denominators.
    # Record each probability vector as integers of total mass 32b.
    data = []
    ii, jj = np.indices((32, 32))
    for a, b in ((2, 7), (7, 13), (13, 17)):
        rows, p, q = rounded(a, b)
        mat = np.block([[(ii+jj) % 32 < n for n in row] for row in rows])
        p, q = np.repeat(p, 32), np.repeat(q, 32)
        assert np.all(p @ mat == 32*a) and np.all(mat @ q == 32*a)
        data.append((a, b, mat, p, q))

    def couple(distributions):
        total = int(sp.ilcm(*(int(s.sum()) for s in distributions)))
        endpoints = [s.cumsum()*(total//s.sum()) for s in distributions]
        grid = np.unique(np.concatenate(([0], *endpoints)))
        return np.diff(grid), [np.searchsorted(e, grid[1:]) for e in endpoints]

    p, rows = couple([r for _, _, _, r, _ in data])
    q, cols = couple([c for _, _, _, _, c in data])
    for (a, b, m, _, _), i, j in zip(data, rows, cols):
        joint = m[np.ix_(i, j)]
        assert np.all(b*(joint @ q) == a*q.sum())
        assert np.all(b*(p @ joint) == a*p.sum())
    print(len(examples), 'exact rounding examples and three coupled binary arrays.')


def hard_phases():
    """Small instances of the counting family, independent of the number-field proof."""
    t = sp.Symbol('t')
    count = 0
    for n, h in ((2, 4), (4, 2), (8, 2)):
        seen = set()
        for a in product(range(2**(h-1)), repeat=n-1):
            f = t**(2*n)+1+2*sum(w*(t**i+t**(2*n-i))
                                 for i, w in enumerate(a, 1))
            coefficients = sp.Poly(f, t).all_coeffs()
            assert max(coefficients) < 2**h and coefficients[n] == 0
            assert coefficients == coefficients[::-1]
            shifted = sp.Poly(f.subs(t, t+1), t).all_coeffs()
            assert all(c % 2 == 0 for c in shifted[1:]) and shifted[-1] % 4 == 2
            assert f not in seen
            seen.add(f)
        count += len(seen)
    print(count, 'reciprocal polynomials pass the exact coefficient and Eisenstein tests.')


def compose():
    """All 9^5 histories of two anticommuting rotations, one exchange."""
    a = np.array([[0, 1], [1, 0]])
    b = np.diag([1, -1])
    p, q = np.kron(a, a), np.kron(b, a)
    assert np.array_equal(p@q, -q@p)
    eye = np.eye(4)
    c, s = 1/np.sqrt(3), np.sqrt(2/3)
    target = (c*eye+1j*s*q) @ (c*eye+1j*s*q) @ (c*eye+1j*s*p)
    row, col = np.indices((3, 3)).reshape(2, -1)
    x, y = np.ones(9), np.where(row == col, 2, -1)/np.sqrt(2)
    normalizer = np.sqrt(x@x+y@y)
    # Check each physical branch including the probability factor.
    def operators(pauli, sign):
        return (x[:, None, None]*eye +
                1j*sign*y[:, None, None]*pauli) / normalizer

    error = row != col
    one = operators(p, 1)
    count = 0
    total = 0.
    for outcome, branch in enumerate(one):
        # The next angle is twice the first. The four subrotations have
        # angles +/- the first. Each lab uses only its own first record.
        alice = [-1] + [1-2*int(row[outcome] == j) for j in range(3)]
        bob = [1] + [1-2*int(col[outcome] == j) for j in range(3)]
        assert sum(u*v for u, v in zip(alice, bob)) == 2*(-1)**int(error[outcome])
        circuit = branch[None]
        errors = (p if error[outcome] else eye)[None]
        for u, v in zip(alice, bob):
            step = operators(q, u*v)
            step_err = np.where(error[:, None, None], q, eye)
            circuit = (step[:, None] @ circuit).reshape(-1, 4, 4)
            errors = (step_err[:, None] @ errors).reshape(-1, 4, 4)
        corrected = errors.conj().transpose(0, 2, 1) @ circuit
        ratios = (corrected @ target.conj().T)[:, 0, 0]
        assert np.allclose(corrected, ratios[:, None, None]*target, atol=1.e-13, rtol=0)
        total += np.linalg.norm(ratios)**2
        count += len(ratios)
    assert count == 9**5 and abs(total-1) < 1.e-12
    print(count, 'histories checked numerically including Pauli correction and total probability.')


def privacy():
    """Table encoding of a joint function, including either omission."""
    f = [[0, 0, 1], [1, 0, 1], [1, 1, 1]]
    laws = {}
    for a, b in product(range(3), repeat=2):
        law = Counter()
        for perm in permutations(range(3)):
            for pad in product(range(2), repeat=3):
                table = [None]*3
                for t in range(3):
                    table[perm[t]] = f[a][t] ^ pad[perm[t]]
                j = perm[b]
                assert table[j] ^ pad[j] == f[a][b]
                law[tuple(table), (j, pad[j])] += 1
        for mask in (1, 2, 3):
            marginal = Counter()
            for records, mass in law.items():
                marginal[tuple(r for i, r in enumerate(records) if mask & (1 << i))] += mass
            key = (mask, f[a][b] if mask == 3 else None)
            assert laws.setdefault(key, marginal) == marginal
    assert laws[3, 0].keys().isdisjoint(laws[3, 1])
    print('Table privacy and both one-word omissions verified exactly.')


if __name__ == '__main__':
    cubic()
    balance()
    hard_phases()
    compose()
    privacy()
