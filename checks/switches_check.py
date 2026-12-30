"""Finite checks for SWITCHES.md.

Exact integer matrices for the quantum operations of small incidence trees.
Separate numerical checks of the entropy lemma, with quantum residuals.
No search over all protocols is claimed.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

import numpy as np


def parity(i, j):
    return (i & j).bit_count() % 2


def app(rows, z):
    return sum(parity(row, z) << k for k, row in enumerate(rows))


def powerset(indices):
    return [set(s) for k in range(len(indices)+1)
            for s in combinations(indices, k)]


def protocol(n, edges, allowed):
    """An edge (p, v, G) maps p's input to v using the bit rows of G.

    Positive vertices are laboratories, negative ones are sources.
    Enumerate source basis terms before computing shifts. For every record
    compare the whole effect, including coherences, to the desired projector.
    """
    labs = [0] + [v for p, v, g in edges if v > 0]
    origins = [v for p, v, g in edges if v < 0]
    width = {0: n, **{v: len(g) for p, v, g in edges}}
    parent = {v: p for p, v, g in edges}
    assert all((p < 0) != (v < 0) for p, v, g in edges)
    q = 1 << n

    def words(sites):
        return product(*(range(1 << width[i]) for i in sites))

    def recurse(z, offsets):
        w = {0: z}
        for p, v, g in edges:
            w[v] = app(g, w[p]) ^ offsets.get(v, 0)
        return w

    def path(v):
        while v:
            yield v
            v = parent[v]

    # Check cut and code conditions for each possible target set.
    for group in allowed:
        paths = [set(path(v)) for v in group]
        cap = min(sum(width[i] for i in cut) for cut in powerset(parent)
                  if all(cut & p for p in paths))
        assert cap >= n
        assert all(any(recurse(z, {})[v] for v in group)
                   for z in range(1, q))
    direction = [recurse(1 << j, {}) for j in range(n)]

    # Each source contributes one uniform y. The laboratory computes
    # the shift coherently and measures it, then measures the other register.
    blocks = {}
    for z in range(q):
        for y in words(origins):
            basis = {0: z, **dict(zip(origins, y))}
            shifts = {}
            for p, v, g in edges:
                if v < 0:
                    shifts[v] = basis[v] ^ app(g, basis[p])
                else:
                    basis[v] = app(g, basis[p])
            assert basis == recurse(z, shifts)
            block = blocks.setdefault(tuple(shifts.items()), {})
            assert z not in block
            block[z] = basis
    assert len(blocks) == 1 << sum(width[i] for i in origins)

    for active in [set(), *allowed]:
        normal = len(blocks) << sum(width[i] for i in labs if i not in active)
        effects = np.zeros((q, q, q), dtype=np.int64)
        for shifts, basis in blocks.items():
            assert len(basis) == q
            off = recurse(0, dict(shifts))
            decode = {tuple(basis[z][i] ^ off[i] for i in sorted(active)): z
                      for z in range(q)}
            for record in words(labs):
                out = dict(zip(labs, record))
                row = np.zeros(q, dtype=np.int64)
                for z in range(q):
                    if all(basis[z][i] == out[i] for i in active):
                        row[z] = (-1)**sum(parity(out[i], basis[z][i]) for i in labs
                                           if i not in active)
                if not any(row):
                    continue
                if active:
                    b = decode[tuple(out[i] ^ off[i] for i in sorted(active))]
                else:
                    b = sum((sum(parity(out[i], d[i]) for i in labs) % 2) << j
                            for j, d in enumerate(direction))
                effects[b] += np.outer(row, row)
        for b in range(q):
            if active:
                target = np.zeros((q, q), dtype=np.int64)
                target[b, b] = normal
            else:
                phase = [(-1)**parity(b, z) for z in range(q)]
                target = np.outer(phase, phase) * (normal//q)
            assert np.array_equal(effects[b], target)
    return len(allowed)+1


def examples():
    pairs = [{1, 2}, {1, 3}, {2, 3}, {1, 2, 3}]
    separate = [(0, -i, [i]) for i in (1, 2, 3)] + [
        (-i, i, [1]) for i in (1, 2, 3)]
    common = [(0, -1, [1, 2])] + [(-1, i, [i]) for i in (1, 2, 3)]
    # A relay can itself switch. The source below the relay serves two
    # different children. There is a third branch directly from the input.
    fork = [(0, -1, [1, 2]), (-1, 1, [1, 2]), (1, -2, [2, 1]),
            (-2, 2, [2]), (-2, 3, [1]), (0, -3, [3]), (-3, 4, [1])]
    # Non-injective source maps, a zero-width share, and a copied index.
    copy = [(0, -1, [1, 1]), (-1, 1, [2]), (-1, 2, []),
            (1, -2, [1]), (-2, 3, [1]), (-2, 4, [1])]
    return (protocol(2, separate, pairs) + protocol(2, common, pairs) +
            protocol(2, fork, [{1}, {2, 3}, {2, 4}, {3, 4}, {1, 3}]) +
            protocol(1, copy, [{1}, {3}, {4}, {2, 3}, {3, 4}]))


def entropy(eigenvalues):
    p = eigenvalues[eigenvalues > 1e-14]
    return float(-p @ np.log2(p))


def reduced(state, keep):
    keep = sorted(keep)
    axes = keep+[i for i in range(state.ndim) if i not in keep]
    m = state.transpose(axes).reshape(1 << len(keep), -1)
    return m @ m.conj().T


def split_test(seed):
    # Y, M, E1, E2, E3 in a pure conditional state. Draw a complex
    # instrument on the four local halves, leaving a qubit M for each word.
    rng = np.random.default_rng(seed)

    def isometry(h, w):
        unitary, _ = np.linalg.qr(rng.normal(size=(h, w)) +
                                  1j*rng.normal(size=(h, w)))
        return unitary

    dims = (2,)*5
    local = isometry(16, 16).reshape(8, 2, 16)
    lam = np.array([1.])
    for t in rng.uniform(.07, .93, 4):
        lam = np.kron(lam, [t, 1-t])
    operations = [isometry(4, 2).reshape(2, 2, 2) for _ in range(3)]
    # Registers 0,1 are Y,M. Residuals 2,3,4 have word indices -2,-3,-4.
    Y, M, D = {0}, {1}, {2, 3, 4}
    X = {-i for i in D}
    incoming = entropy(lam.reshape(2, -1).sum(axis=1))
    outgoing = 0.
    word_probs = []
    for kraus in local:
        psi = (kraus*np.sqrt(lam)).reshape(dims).swapaxes(0, 1)
        prob = np.linalg.norm(psi)**2
        word_probs.append(prob)
        psi /= np.sqrt(prob)
        branches = []
        for bits in product([0, 1], repeat=3):
            ops = [o[b] for o, b in zip(operations, bits)]
            branches.append((bits, np.einsum('ymijk,ai,bj,ck->ymabc', psi, *ops)))

        @lru_cache(None)
        def cached(registers):
            classical = sorted(-i-2 for i in registers if i < 0)
            quantum = {i for i in registers if i >= 0}
            blocks = {}
            for bits, state in branches:
                key = tuple(bits[j] for j in classical)
                blocks[key] = blocks.get(key, 0)+reduced(state, quantum)
            return sum(entropy(np.linalg.eigvalsh(r)) for r in blocks.values())

        def h(registers):
            return cached(frozenset(registers))

        def mi(a, b, c):
            return h(a | c)+h(b | c)-h(c)-h(a | b | c)

        def before(systems):
            return entropy(np.linalg.eigvalsh(reduced(psi, systems)))

        u = {}
        for i in sorted(D):
            u[i] = mi({-i}, Y | {j for j in X if j < -i} | (D-{i}),
                      M | {j for j in X if j > -i})
            assert -1e-9 <= u[i] <= min(h({-i}), before({i}))+1e-9
        for group in powerset(D):
            for keep in powerset(D-group):
                words = {-i for i in group}
                assert sum(u[i] for i in group)+1e-9 >= mi(
                    words, Y, M | (X-words) | keep)
        assert sum(u.values()) <= (sum(before({i}) for i in D)-before(Y | D)
                                   + h(Y | D | X)-h(D | X)+1e-9)
        incoming -= prob*(h(Y | X)-h(X))
        outgoing += prob*sum(u.values())
    assert abs(sum(word_probs)-1) < 1e-10
    assert incoming+outgoing <= entropy(np.array(word_probs))+1e-9


def affine_records():
    """Two one-qubit blocks with a fixed hidden selector, all raw words."""
    indices = range(4)
    group = [g for g in product(indices, repeat=2)
             if len({app(g, x) for x in indices}) == 4]
    assert len(group) == 6
    pairs = list(product(indices, repeat=2))

    def apply(p, w):
        return sum(parity(p, x) << i for i, x in enumerate(w))

    by_answer, input_laws, table_laws = {}, [], []
    for p, w, local in product([1, 2, 3], pairs, indices):
        answer = apply(p, w) ^ local
        records = Counter()
        for g in group:
            q, = [t for t in [1, 2, 3]
                  if all(parity(t, app(g, x)) == parity(p, x) for x in indices)]
            for h in pairs:
                index = tuple(app(g, x) ^ z for x, z in zip(w, h))
                z = local ^ apply(q, h)
                assert apply(q, index) ^ z == answer
                records[index, q, z] += 1
        assert records == by_answer.setdefault(answer, records)
        inputs, tables = Counter(), Counter()
        for (index, q, z), count in records.items():
            inputs[index] += count
            tables[q, z] += count
        input_laws.append(inputs)
        table_laws.append(tables)
    assert len(by_answer) == 4
    assert all(c == input_laws[0] for c in input_laws)
    assert all(c == table_laws[0] for c in table_laws)


if __name__ == '__main__':
    affine_records()
    print(f'{examples()} settings, all shifts and measurement effects exact')
    for seed in range(4):
        split_test(seed)
    print('32 complex conditional states, all coalitions and four word budgets checked')
