"""Finite tests for ROBUST-SUMS.md, separate from the general proof.

Exercise polar reversal on noncommuting measurements, a joint clipped
test on an entangled input and the exact action on character lists.
"""
from itertools import product

import numpy as np


def close(a, b):
    np.testing.assert_allclose(a, b, atol=5e-10, rtol=5e-10)


def positive(a):
    close(a, a.conj().T)
    assert np.linalg.eigvalsh(a).min() > -1e-9


def unitary(n, rng):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))[0]


def local(q, rng, near):
    """Use random rank-one PVMs, also near a shifted classical table."""
    t = 4/(25*q*q)
    eye = np.eye(q, dtype=complex)
    v = []
    for h in range(q):
        w = unitary(q, rng)
        if near:
            w = np.linalg.qr(np.roll(eye, h, axis=1) + near*w)[0]
        v.append([np.outer(b, b.conj()) for b in w.T])
    projectors = np.array(v)
    close(projectors.sum(axis=1), np.tile(eye, (q, 1, 1)))
    raw = np.vstack([np.vstack(projectors[:, a]) for a in range(q)])/np.sqrt(q)
    reverse, k_mat = [], np.zeros((q**3, q**3), dtype=complex)
    delta, average = 0*eye, 0*eye
    for a in range(q):
        block = np.vstack(projectors[:, a])
        left, s, vh = np.linalg.svd(block, full_matrices=False)
        reverse.append(left @ vh)
        root = (vh.conj().T*s) @ vh
        close(block, left @ vh @ root)
        indices = slice(a*q*q, (a+1)*q*q)
        k_mat[indices, indices] = block @ block.conj().T-np.eye(q*q)
        m = sum(projectors[:, a])
        average += root/q
        delta += (m-eye) @ (m-eye)/q
    reverse = np.vstack(reverse)/np.sqrt(q)
    close(raw.conj().T @ raw, eye)
    close(reverse.conj().T @ reverse, eye)
    close(raw.conj().T @ reverse, average)
    positive(delta/2-eye+average)
    close(raw.conj().T @ k_mat @ raw, delta)
    second = (k_mat @ raw).conj().T @ (k_mat @ raw)
    positive(q*delta-second)
    # Diagonalize once. Changing the character only changes eigenvectors.
    vals, basis = np.linalg.eigh(k_mat)
    mean, moment, mgf, mgf2, d0 = [0*eye for _ in range(5)]
    settings = []
    charges = np.arange(q**3)//q % q
    for eta in range(q):
        rotation = np.exp(-2j*np.pi*eta*charges/q)
        vectors = rotation[:, None]*basis
        x = (q*(eta == 0)-1)*(vals-vals**2/(2*q))
        settings.append((vectors, x))
        v = vectors.conj().T @ raw

        def pull(y):
            return (v.conj().T*y) @ v/q

        mean += pull(x)
        moment += pull(x*x)
        mgf += pull(np.exp(-t*x))
        mgf2 += pull(np.exp(-2*t*x))
        d0 += pull(vals*vals)
    close(mean, delta-(second-d0)/(2*q))
    positive(mean-(delta+d0/q)/2)
    positive(25*q*q*mean/8-moment)
    positive(eye-t*delta/4-mgf)
    positive(eye-mgf2)
    return raw, reverse, mgf, settings, charges


def joint(rng, near):
    """Use both orientations of the clipped test on two binary sites."""
    q, t = 2, 1/25
    raw, reverse, mgf, settings, charges = local(q, rng, near)
    # State close to perfect correlated answers for low noise.
    state = np.eye(2).ravel()/np.sqrt(2)
    psi = np.kron(raw, raw) @ state
    alt = np.kron(reverse, reverse) @ state
    d = (1-state @ np.kron(mgf, mgf) @ state).real
    assert np.linalg.norm(psi-alt)**2 <= 4*d/t+1e-10
    shift = (charges[:, None]+charges).ravel() % 2
    letters = np.arange(8)//4
    F = np.zeros((64, 64), dtype=complex)
    for (v1, x1), (v2, x2) in product(settings, repeat=2):
        y = (x1[:, None]+x2).ravel()
        v = np.kron(v1, v2)
        F += (v*np.maximum(1-np.exp(-t*y), 1-q)) @ v.conj().T/4
    assert (psi.conj() @ F @ psi).real >= d-1e-10
    assert np.linalg.norm(F @ psi)**2 <= 2*d+1e-10
    for table in product(range(2), repeat=4):
        decoder = np.array(table)[(2*letters[:, None]+letters).ravel()]
        good = decoder == shift
        positive(-F[np.ix_(good, good)])
        error = np.linalg.norm(psi[~good])**2
        assert d <= (np.sqrt(2)+np.sqrt(3))**2*error+1e-10
        # All proper parity terms disappear.
        def bias(tab):
            signs = np.array(tab)[(2*letters[:, None]+letters).ravel()]
            return abs(psi)**2 @ ((1-2*shift)*signs)
        parity = np.array([1, -1, -1, 1])
        signs = 1-2*np.array(table)
        close(bias(signs), (parity @ signs)*bias(parity)/4)


def lists(base, rank):
    """A=(Z/base^2)^rank, H=base*A, in additive character coordinates."""
    mod = base**2
    chars = list(product(range(base), repeat=rank))
    q = len(chars)
    sites = list(product(range(mod), repeat=rank))

    def add(i, j):
        return chars.index(tuple((x+y) % base for x, y in zip(chars[i], chars[j])))

    vectors = np.vstack((np.zeros(q-1, dtype=int), np.eye(q-1, dtype=int)))
    action = [np.stack([vectors[add(i, j)]-vectors[i]
                        for j in range(1, q)], axis=1) for i in range(q)]
    for i, j in product(range(q), repeat=2):
        assert np.array_equal(action[i] @ action[j], action[add(i, j)])
    # Dual action on every valid list, including the noncyclic example.
    count = 0
    for lifts in product(chars, repeat=q-1):
        labels = np.array(chars[1:])+base*np.array(lifts)
        orbit = [(a.T @ labels) % mod for a in action]
        for m in orbit:
            assert np.array_equal(m % base, chars[1:])
        assert len({tuple(m.ravel()) for m in orbit}) == q
        count += 1
    # A single average detects invalidity and mismatches together.
    inputs = np.array(list(product(sites, repeat=3)))
    sums = inputs.sum(axis=1) % mod
    keep = (sums % base == 0).all(axis=1)
    inputs = inputs[keep]
    sums = sums[keep]
    targets = np.array(chars)
    phases = np.exp(2j*np.pi*np.arange(mod)/mod)
    for char in targets[1:]:
        character = phases[(sums @ char) % mod]
        labels = np.array(list(product(sites, repeat=3)))
        for block in np.array_split(labels, max(1, len(labels)//128)):
            exps = inputs.reshape(len(inputs), -1) @ block.reshape(len(block), -1).T
            mse = np.mean(abs(phases[exps % mod]-character[:, None])**2, axis=0)
            valid = (block % base == char).all(axis=(1, 2))
            equal = (block == block[:, :1]).all(axis=(1, 2))
            close(mse, 2*~(valid & equal))
    return count, len(sites)**3*(q-1)


def clipped(rng):
    hits = 0
    for q in range(2, 9):
        for s in (2, 11, 3072):
            vals = rng.uniform(-1, q-1, (64, s))
            settings = rng.integers(0, q, size=vals.shape)
            b = vals-vals*vals/(2*q)
            y = np.stack([((q*(settings == i)-1)*b).sum(axis=1) for i in range(q)])
            close(y.sum(axis=0), np.zeros(64))
            statistic = 1-np.exp(-4*y/(25*q*q))
            hits += (statistic < 1-q).sum()
            assert np.max(np.maximum(statistic, 1-q).sum(axis=0)) < 1e-10
    assert hits > 0


if __name__ == "__main__":
    rng = np.random.default_rng(51)
    for q in (2, 3, 4, 5):
        for near in (0, 1e-5, .03):
            local(q, rng, near)
    for near in (0, 1e-5, .03):
        joint(rng, near)
    clipped(rng)
    counts = [lists(2, 1), lists(3, 1), lists(2, 2)]
    print(f"12 local reversals, 48 decoder tests, {sum(c for c, _ in counts)} lists, "
          f"{sum(c for _, c in counts)} whole-character tests passed")
