"""Exact line averages and numerical derivative checks for PRECISION.md."""
from fractions import Fraction
from itertools import product
from math import isqrt

import numpy as np


def act(matrix, tensor, axis):
    product_ = np.tensordot(matrix, tensor, axes=(1, axis))
    return np.moveaxis(product_, 0, axis)


def tensor_power(matrix, tensor):
    for axis in range(tensor.ndim):
        tensor = act(matrix, tensor, axis)
    return tensor


def outer(values, m):
    result = np.array(values, dtype=object)
    for _ in range(m-1):
        result = np.multiply.outer(result, values)
    return result


def check_lines(n, v, total, height):
    """Integers at all entries and exact weights along every line."""
    assert n.min() >= 0 and n.max() <= height
    for axis in range(n.ndim):
        assert np.all(np.tensordot(v, n, axes=(0, axis)) == total)


def dyadic(m, length):
    """Use exact integer arithmetic scaled by 2^(L-1)."""
    h = 25 if m == 2 else 4*3**m
    d = 2**(length-1)
    v = [d >> i for i in range(1, length)] + [1]
    assert sum(v) == d
    values = [2**i-1 for i in range(1, length)]
    b = outer(values, m)
    a = np.eye(length, length-1, dtype=int)
    a[1:] -= 2*np.eye(length-1, dtype=int)
    a[-1, -1] = -1
    assert not np.any(v @ a)
    lo, hi = (h*d+6)//7, (6*h*d)//7
    tests = (range(lo, hi+1) if m == 2 and length <= 6 else
             (lo, lo+1, h*d//3, h*d//2+1, hi-1, hi))
    for t in tests:
        c = ((t*b+d//2)//d)*d-t*b
        assert np.all(2*abs(c) <= d)
        grid = t + tensor_power(a, c)
        assert np.all(grid % d == 0)
        check_lines(grid//d, v, t, h)
    return len(tests)


def rational(m, numerator, denominator):
    """Tensor correction for the finite rational variant."""
    k = denominator.bit_length()-1
    v = [2**i for i in range(k)] + [denominator-2**k+1]
    b = np.zeros((k+1, k), dtype=object)
    for i in range(k-1):
        b[i, i] = 2
        b[i+1, i] = -1
    b[:-1, -1] = [-((v[-1] >> i) & 1) for i in range(k-1)] + [-(v[-1] >> (k-1))]
    b[-1, -1] = 1
    assert np.all(v @ b == 0) and max(abs(b).sum(axis=1)) <= 4
    # Solve B z = 1 - denominator e_0 by back substitution.
    z = [0]*(k-1) + [1]
    for i in range(k-1, 0, -1):
        z[i-1] = (2*z[i] if i < k-1 else 0)+b[i, -1]-1
    x = [1-denominator]+[1]*k
    assert list(b @ z) == x
    h = 4*4**m
    base = h*numerator*(1-outer(x, m))
    assert np.all(base % denominator == 0)
    terms = (h*numerator*outer(z, m)+denominator//2)//denominator
    n = base//denominator + tensor_power(b, terms)
    check_lines(n, v, h*numerator, h)


def infinite(m, length):
    """Check the exact boundary identity at lambda = sqrt(2)-1.

    Keep the first L entries of each infinite axis. Round with integer
    square roots, and represent every residual in the basis 1, sqrt(2).
    """
    h = 25 if m == 2 else 4*3**m
    t = h*outer([2**i-1 for i in range(1, length+1)], m)
    rounded = np.vectorize(lambda a: (isqrt(8*a*a)+1)//2-a, otypes=[object])(t)
    u, w = rounded+t, -t  # C = u + w sqrt(2)
    a = np.eye(length, dtype=int)-2*np.eye(length, k=-1, dtype=int)
    n = tensor_power(a, rounded)
    assert n.min() >= 0 and n.max() <= h
    assert np.all(tensor_power(a, u) == n+h)
    assert np.all(tensor_power(a, w) == -h)
    weights = [2**i for i in reversed(range(length))]
    for axis in range(m):
        for c, diff in ((u, n+h), (w, np.full_like(n, -h))):
            last = c
            for j in range(m):
                if j != axis:
                    last = act(a, last, j)
            assert np.array_equal(np.tensordot(weights, diff, axes=(0, axis)),
                                  np.take(last, -1, axis=axis))


def codes():
    """Kraft sums, expected lengths and worst-case bounds, exactly."""
    residue = [4]*7+[5]*18
    assert sum(Fraction(1, 2**n) for n in residue) == 1
    mean = Fraction(sum(residue), 25)
    for length in [*range(4, 95), 128, 256, 1024]:
        fixed = (length-3).bit_length()
        tail = [3+min(k, fixed) for k in range(1, length-1)]
        lengths = [1, 2, *tail]
        assert sum(Fraction(1, 2**n) for n in lengths) <= 1
        assert max(lengths) <= 3+(length-1).bit_length()
        avg = sum(x << (length-i-1) for i, x in enumerate(lengths, 1) if i < length)
        avg = Fraction(avg + lengths[-1], 2**(length-1))
        assert avg <= Fraction(9, 4) and avg + mean + 1 < 8
    print('Prefix lengths checked through 1024 levels, including a shift by pi/4.')


def quantum_exchange():
    """Vary two instruments, the source and the gate through a fixed swap."""
    rng = np.random.default_rng(892)

    def noise(n, m):
        return rng.normal(size=(n, m)) + 1j*rng.normal(size=(n, m))

    def moving(n, m):
        q = np.linalg.qr(noise(n, m))[0]
        a = noise(n, n)
        return q, (a-a.conj().T) @ q

    # Each instrument returns a classical bit (recorded coherently),
    # a retained qubit and a transmitted qubit, in this order.
    left, dleft = moving(8, 4)
    right, dright = moving(8, 4)
    psi, dpsi = moving(4, 1)
    u, du = moving(4, 4)
    eye = np.eye(4)

    def append(vector):
        return np.kron(eye, vector).reshape(2, 2, 2, 2, 4).transpose(
            0, 2, 1, 3, 4).reshape(16, 4)

    def receive(matrix):
        # Get both letters first, then the two post-exchange memories.
        return matrix.reshape((2,)*6+(4,)).transpose(
            0, 3, 1, 5, 4, 2, 6).reshape(64, 4)

    g = np.kron(left, right)
    dg = np.kron(dleft, right)+np.kron(left, dright)
    s, ds = append(psi), append(dpsi)
    t, dt = u.conj().T, du.conj().T
    j = receive(g @ s @ t)
    dj = receive((dg @ s + g @ ds) @ t + g @ s @ dt)
    k = j.conj().T @ dj
    local = s.conj().T @ (g.conj().T @ dg @ s + ds)
    assert np.allclose(j.conj().T @ j, eye, atol=1.e-13)
    assert np.allclose(k, u @ local @ t + u @ dt, atol=1.e-13)
    assert np.allclose(local+local.conj().T, 0, atol=1.e-13)
    x = np.array([[0, 1], [1, 0]], complex)
    for a, b in product((x, 1j*np.array([[0, -1], [1, 0]]), np.diag([1, -1])),
                        repeat=2):
        assert abs(np.trace(np.kron(a, b) @ local)) < 1.e-13
    print('Quantum exchange with simultaneous letters and varying source checked.')


def derivatives():
    """Numerical polar and commutator tests, with a branch changing rank."""
    x = np.array([[0, 1], [1, 0]], complex)
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    eye, zero = np.eye(4), np.zeros((4, 4), complex)
    paulis = (x, y, z)
    rng = np.random.default_rng(131)

    def random_unitary():
        return np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))[0]

    local = np.kron(random_unitary(), random_unitary())

    def insert(ancilla):
        # Ideal qubits in order A,B. Memory outputs A,A',B,B'.
        return local @ np.kron(eye, ancilla.reshape(-1, 1)).reshape(
            2, 2, 2, 2, 4).transpose(0, 2, 1, 3, 4).reshape(16, 4)

    j0, j1 = insert(eye[:, 0]), insert(eye[:, -1])
    assert np.allclose(j0.conj().T @ j1, zero)

    def reshape(j):
        # Memory columns are indexed by j,i,s in that order.
        return j.reshape(4, 4, 2, 2).transpose(1, 3, 2, 0).reshape(4, 16)

    def partial(a):
        return np.trace(a.reshape(4, 4, 4, 4), axis1=0, axis2=2)

    def polar(w, gamma):
        u, s, vh = np.linalg.svd(w, full_matrices=False)
        return (u * (s/np.hypot(s, gamma))) @ vh

    assert np.linalg.matrix_rank(reshape(j0)) == 2
    for p, (q, t, r) in product(paulis, ((x, y, z), (y, z, x), (z, x, y))):
        gen = np.kron(p, r)
        test, obs = np.kron(p, q), np.kron(np.eye(2), t)
        for h in (0., 1.e-2, 1.e-4, -1.e-6, 1.e-8):
            c, s = np.cos(h), np.sin(h)
            rotation = c*eye+1j*s*gen
            j = (c*j0+s*j1) @ rotation
            dot = (-s*j0+c*j1) @ rotation+1j*j @ gen
            assert np.allclose(j.conj().T @ j, eye, atol=1.e-13)
            k = j.conj().T @ dot
            assert np.allclose(k, 1j*gen, atol=1.e-13)
            exact = np.trace(k @ (test @ obs-obs @ test))
            assert abs(exact+8) < 1.e-12
            gamma = max(1.e-5, np.sqrt(abs(h)))
            w = reshape(j)
            v = polar(w, gamma)
            b = v @ np.kron(t, np.eye(8)) @ v.conj().T
            assert np.linalg.norm(b, 2) <= 1+1.e-12
            leakage = np.kron(eye, b) @ j-j @ obs
            assert np.linalg.norm(leakage) <= 8*gamma
            dr = partial(dot @ test @ j.conj().T+j @ test @ dot.conj().T)
            error = abs(np.trace(b @ dr)-exact)
            assert error <= 2*np.linalg.norm(dot)*np.linalg.norm(leakage)+1.e-11
            step = 1.e-7
            diff = polar(reshape(j+step*dot), gamma)-v
            assert np.linalg.norm(diff) <= step*np.linalg.norm(dot)/gamma+1.e-11
    print('All nine commutator tests checked numerically through a rank change.')


if __name__ == '__main__':
    count = sum(dyadic(m, length) for m, length in
                ((2, 4), (2, 5), (2, 6), (2, 27), (3, 8), (4, 5), (5, 4)))
    print(count, 'finite tables checked on every line, including last rows.')
    for arity in range(2, 5):
        for a, b in ((1, 2), (1, 7), (4, 11), (16, 31), (23, 64), (73, 127)):
            rational(arity, a, b)
    print('Rational denominators checked in two, three and four dimensions.')
    for arity, size in ((2, 48), (3, 11), (4, 7)):
        infinite(arity, size)
    print('Exact truncated-line identities at sqrt(2)-1, including the residual term.')
    codes()
    derivatives()
    quantum_exchange()
