"""Exact stabilizer updates and finite correlation checks for MAJORITY.md."""
from itertools import combinations, product
from math import gcd, prod, sqrt

import numpy as np


def lists(graph, modulus, labs, cutoff, amplitudes=False):
    """Compute label groups by enumeration, including composite rings.

    A label is (shift, phase), both vectors modulo the same integer.
    A laboratory can hold a whole group of the graph's vertices.
    """
    n = len(labs)
    q = modulus
    sites = sorted(set(labs))
    zero = (0,) * (2*n)
    words = list(product(range(q), repeat=n))

    def add(v, w, k=1):
        return tuple((x+k*y) % q for x, y in zip(v, w))

    def bracket(v, w):
        return sum(v[i+n]*w[i]-w[i+n]*v[i] for i in range(n)) % q

    def at(v, lab):
        return all(owner == lab or (v[i] == v[i+n] == 0)
                   for i, owner in enumerate(labs))

    def gen(word):
        z = [0]*n
        for i, j, weight in graph:
            z[i] += weight*word[j]
            z[j] += weight*word[i]
        return word+tuple(x % q for x in z)

    local = {}
    for site in sites:
        here = [k for k, owner in enumerate(labs*2) if owner == site]
        local[site] = []
        for values in product(range(q), repeat=len(here)):
            v = [0]*(2*n)
            for k, x in zip(here, values):
                v[k] = x
            local[site].append(tuple(v))
    label_group = {gen(w) for w in words}
    depth = 0
    orders = set()
    moves = []

    while True:
        # A coset of L has a single commutator character on L.
        # Generate it from a small spanning subset.
        basis = []
        span = {zero}
        for v in sorted(label_group):
            if v not in span:
                basis.append(v)
                span = {add(w, v, k) for w in span for k in range(q)}
        assert span == label_group and len(span) == q**n
        assert all(bracket(v, w) == 0 for v in basis for w in basis)
        reached = {}
        for site, labels in local.items():
            for v in labels:
                key = tuple(bracket(v, w) for w in basis)
                if any(key):
                    reached.setdefault(key, {})[site] = v
                else:
                    assert v in span
        if not reached:
            break
        reps = max(reached.values(), key=len)
        if len(reps) <= cutoff:
            break
        r = next(iter(reps.values()))
        assert all(add(r, v, -1) in label_group for v in reps.values())
        fixed = {v for v in label_group if not bracket(v, r)}
        order = next(k for k in range(1, q+1) if add(zero, r, k) in label_group)
        assert len(fixed)*order == len(label_group)
        new = {add(v, r, k) for v in fixed for k in range(order)}
        assert r in new-label_group and len(new) == len(label_group)
        for site in sites:
            assert (label_group & set(local[site])) <= new
        if amplitudes:
            moves.append((r, new))
        orders.add(order)
        label_group = new
        depth += 1
    assert depth <= q.bit_length()*n
    if amplitudes:
        assert moves
        test_marginals(words, graph, q, labs, cutoff, moves)
    return depth, orders


def test_marginals(words, graph, q, labs, cutoff, moves):
    """Project the actual pure states and compare all small marginals."""
    n = len(labs)
    root = np.exp(2j*np.pi/q)
    psi = np.array([root**sum(t*w[i]*w[j] for i, j, t in graph)
                    for w in words])/sqrt(len(words))
    words_array = np.array(words)

    def apply(v, y):
        z = root**(words_array @ v[n:])
        return np.roll((y*z).reshape((q,)*n), shift=v[:n],
                       axis=tuple(range(n))).reshape(-1)

    def reduced(y, selected):
        rows = [i for i, lab in enumerate(labs) if lab in selected]
        cols = [i for i, lab in enumerate(labs) if lab not in selected]
        t = y.reshape((q,)*n).transpose(rows+cols).reshape(q**len(rows), -1)
        return t @ t.conj().T

    vecs = [psi]
    for r, group in moves:
        # W_r has (2q)th power I. Its order can exceed q at even q.
        children = []
        for y in vecs:
            orbit = [y]
            for _ in range(2*q-1):
                orbit.append(apply(r, orbit[-1]))
            assert np.allclose(apply(r, orbit[-1]), y)
            for eig in np.fft.fft(orbit, axis=0)/(2*q):
                if np.linalg.norm(eig) > 1e-10:
                    for v in group:
                        assert np.isclose(abs(np.vdot(eig, apply(v, eig))),
                                          np.vdot(eig, eig))
                    children.append(eig)
        vecs = children
        for subset in combinations(sorted(set(labs)), cutoff):
            assert np.allclose(sum(reduced(y, subset) for y in vecs),
                               reduced(psi, subset), atol=2e-12, rtol=0)


def stabilizers():
    count = changed = 0
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        for edges in product((0, 1), repeat=len(pairs)):
            graph = [(i, j, 1) for (i, j), e in zip(pairs, edges) if e]
            depth, _ = lists(graph, 2, list(range(n)), 2)
            count += 1
            changed += depth > 0
    assert 0 < changed < count

    # Two copies of a GHZ graph, grouped by laboratory, take two steps.
    two = [(0, 1, 1), (0, 2, 1), (3, 4, 1), (3, 5, 1)]
    assert lists(two, 2, [0, 1, 2]*2, 2, True) == (2, {2})
    for q in (2, 3, 4, 6):
        for weight in range(1, q):
            star = [(0, 1, weight), (0, 2, weight)]
            depth, orders = lists(star, q, [0, 1, 2], 2, True)
            assert depth and prod(orders) >= q//gcd(q, weight)
            count += 1
    return count, changed


def marginal(psi, size, subset):
    other = [i for i in range(size) if i not in subset]
    t = psi.reshape((2,)*size).transpose(subset+other).reshape(2**len(subset), -1)
    return t @ t.conj().T


pauli = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
         np.diag([1, -1])]


def correlation(pair):
    """Whiten on the centered Hermitian space with the geometric mean."""
    ms = [np.trace(pair.reshape(2, 2, 2, 2), axis1=i, axis2=i+2) for i in (1, 0)]
    bases = []
    for tau in ms:
        p, v = np.linalg.eigh(tau)
        if p[0] < 1e-12:
            return 0.
        root = (v*np.sqrt(p)) @ v.conj().T
        ops = np.array([a-np.trace(tau @ a)*pauli[0] for a in pauli[1:]])
        gram = np.einsum('aij,bji->ab', root @ ops, root @ ops).real
        a = np.linalg.solve(np.linalg.cholesky(gram), ops.reshape(3, -1))
        bases.append(a.reshape(3, 2, 2))
    form = np.array([[np.trace(pair @ np.kron(x, y)).real
                      for y in bases[1]] for x in bases[0]])
    return np.linalg.norm(form, 2)


def dicke(n, k):
    mask = np.array([x.bit_count() == k for x in range(1 << n)])
    return mask/np.linalg.norm(mask)


def dicke_check():
    count = 0
    for n in range(2, 14):
        for k in range(1, n):
            pair = marginal(dicke(n, k), n, [0, 1])
            observed = correlation(pair)
            assert np.isclose(observed, sqrt(k*(n-k))/(n-1))
            assert n < 4 or observed <= 2/3+1e-13
            count += 1
    return count


def check_variance(n, sources, rng):
    """Optimize the variance ratio over all local Hermitian operators.

    The Pauli products below use the ordinary second moment in the
    actual global state, independently of the pair-bound calculation.
    """
    psi = np.array([1.])
    incident = [[] for _ in range(n)]
    coefficients = []
    m = 0
    for sites, state in sources:
        r = len(sites)
        psi = np.kron(psi, state)
        matrix = np.zeros((n, n))
        for a, i in enumerate(sites):
            matrix[i, i] = 1.
            incident[i].append(m+a)
            for b in range(a):
                j = sites[b]
                pair = marginal(state, r, [a, b])
                matrix[i, j] = matrix[j, i] = correlation(pair)
        assert matrix.max() < 1+1e-12
        coefficients.append(matrix)
        m += r
    vecs = []
    local = []
    for positions in incident:
        vectors = []
        for s in list(product(pauli, repeat=len(positions)))[1:]:
            v = psi.reshape((2,)*m)
            for a, pos in zip(s, positions):
                v = np.moveaxis(np.tensordot(a, v, axes=(1, pos)), 0, pos)
            v = v.reshape(-1)
            vectors.append(v - psi*np.vdot(psi, v))
        x = np.array(vectors).T
        g = (x.conj().T @ x).real
        d, u = np.linalg.eigh(g)
        assert min(d) > 1e-9
        vecs.append(x @ (u/np.sqrt(d)))
        local.append(len(vectors))
    columns = np.hstack(vecs)
    gram = (columns.conj().T @ columns).real
    for w in [np.ones(n)/n, *rng.dirichlet(np.ones(n), 8)]:
        rate = max(sqrt(w @ (mat**2) @ w) for mat in coefficients)
        root = np.repeat(np.sqrt(w), local)
        optimum = np.linalg.eigvalsh(root[:, None]*gram*root[None, :])[-1]
        assert optimum <= rate + 1e-10, (optimum, rate)


def networks():
    rng = np.random.default_rng(454)
    count = 0
    for incidence in (((0, 1, 2), (0, 1, 2)),
                      ((0, 1, 2), (1, 2, 3)),
                      ((0, 1, 2), (1, 2, 3), (3, 0, 1))):
        n = 1+max(max(sites) for sites in incidence)
        for j in range(5):
            sources = []
            for i, sites in enumerate(incidence):
                if j <= i:
                    state = dicke(len(sites), 1+(i % 2))
                else:
                    state = rng.normal(size=8)+1j*rng.normal(size=8)
                    state /= np.linalg.norm(state)
                sources.append((sites, state))
            check_variance(n, sources, rng)
            count += 1
    return count


if __name__ == "__main__":
    cases, changed = stabilizers()
    print(f"{cases} graph examples including {changed} simple graphs with dephasing")
    print(f"{dicke_check()} Dicke coefficients and {networks()} network variance tests passed")
