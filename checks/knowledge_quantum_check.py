"""Exact partitions with shared coins, independent GHZ states or Bell pairs.

See KNOWLEDGE-COST.md and SOURCE-SIZE.md. The calculations use integers,
fractions and small exactly representable Gaussian integers. The 18 rays are from Cabello, Estebaranz and García-Alcaine,
https://arxiv.org/abs/quant-ph/9706009, equations (1) to (9).
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

if __package__:
    from .disclosure_check import partition, projects
else:
    from disclosure_check import partition, projects

V = [(0,0,0,1), (0,0,1,0), (1,1,0,0), (1,-1,0,0), (0,1,0,0), (1,0,1,0),
     (1,0,-1,0), (1,-1,1,-1), (1,-1,-1,1), (0,0,1,1), (1,1,1,1), (0,1,0,-1),
     (1,0,0,1), (1,0,0,-1), (0,1,-1,0), (1,1,-1,1), (1,1,1,-1), (-1,1,1,1)]
COLOR = [0,1,2,3,4,2,1,4,3,0,2,3,3,0,1,1,2,4]


def dot(u, v):
    return sum(a*b for a,b in zip(u, v, strict=True))


def basis(v):
    """Quaternion basis before division by the common length."""
    a, b, c, d = v
    return [v, (-b,a,-d,c), (-c,d,a,-b), (-d,-c,b,a)]


def orthogonality():
    edges = {(i,j) for i,j in combinations(range(18), 2) if not dot(V[i],V[j])}
    cliques = [S for S in combinations(range(18), 4) if set(combinations(S, 2)) <= edges]
    assert len(edges) == 63 and len(cliques) == 9
    # In a four-colouring each clique would have one vertex of each colour,
    # hence nine occurrences of colour zero. Each vertex contributes 0 or 2.
    assert all(sum(i in S for S in cliques) == 2 for i in range(18))
    assert all(COLOR[i] != COLOR[j] for i,j in edges) and len(set(COLOR)) == 5
    for v in V:
        assert dot(v,v) > 0
        assert all(dot(b,c) == (i == j)*dot(v,v) for i,b in enumerate(basis(v))
                   for j,c in enumerate(basis(v)))
    for u, v in product(V, repeat=2):
        assert all(dot(b, c) == dot(u, v) for b,c in zip(basis(u), basis(v)))
    print('18 rays, 63 edges, nine cliques with double incidence, a five-colouring.')
    return edges


def quantum(x, y):
    # Born probabilities for |Phi_4> in two real orthonormal bases.
    a, b = V[x], V[y]
    scale = 4*dot(a,a)*dot(b,b)
    return {(i,j): Fraction(dot(u,v)**2, scale)
            for i,u in enumerate(basis(a)) for j,v in enumerate(basis(b)) if dot(u,v)}


def classical(x, y):
    return {(COLOR[x],COLOR[y]): Fraction(1)}


def check(allowed, colors, strategy):
    histories, records = [], []
    perms = list(permutations(range(colors)))
    for h, (x, y) in enumerate(allowed):
        raw = strategy(x, y)
        assert sum(raw.values()) == 1
        if strategy is quantum:
            for i, a in product(range(2), range(4)):
                assert sum(p for pair,p in raw.items() if pair[i] == a) == Fraction(1,4)
        # A fresh hidden common permutation makes both probabilities and
        # supports identical over all plays in each of the two classes.
        obs = Counter()
        for (a,b), p in raw.items():
            for perm in perms:
                obs[perm[a],perm[b]] += p/len(perms)
        permitted = {(a,b) for a,b in product(range(colors), repeat=2) if (a == b) == (x == y)}
        assert obs == {r: Fraction(1,len(permitted)) for r in permitted}
        for r in obs:
            histories.append(h)
            records.append(r)
    equal = [x == y for x, y in allowed]
    assert projects(histories, partition(records), equal)
    for local in zip(*records):
        assert projects(histories, partition(local), [0]*len(allowed))
    print(f'{strategy.__name__}: {len(allowed)} inputs, two classes, {colors} symbols per sender.')


def high_bit(x, modulus):
    """Most significant bit of a residue modulo 2*modulus."""
    return (x % (2 * modulus)) // modulus


def parity_records(n, modulus):
    """Check the joint and all one-deletion marginals, including probabilities."""
    full = [None, None]
    proper = [None] * n
    tested = 0
    for prefix in product(range(modulus), repeat=n-1):
        x = prefix + ((-sum(prefix)) % modulus,)
        answer = high_bit(sum(x), modulus)
        # After local phases, the relative sign of the two GHZ components
        # is (-1)^answer. The Hadamard amplitude numerator is an integer.
        joint_quantum = Counter()
        for out in product(range(2), repeat=n):
            numerator = 1 + (-1)**(answer + sum(out))
            if numerator:
                joint_quantum[out] = Fraction(numerator**2, 2**(n+1))
        assert len(joint_quantum) == 2**(n-1)
        assert all(sum(out) % 2 == answer for out in joint_quantum)
        joint_classical = Counter()
        for coins in product(range(2*modulus), repeat=n-1):
            first = high_bit(sum(coins) - x[0], modulus)
            tail = tuple((r + v) % (2*modulus) for r, v in zip(coins, x[1:], strict=True))
            assert first ^ high_bit(sum(tail), modulus) == answer
            joint_classical[(first,) + tail] += Fraction(1, (2*modulus)**(n-1))
        joint = (joint_classical, joint_quantum)
        if full[answer] is None:
            full[answer] = joint
        assert full[answer] == joint
        for k in range(n):
            views = []
            for distribution in joint:
                assert sum(distribution.values()) == 1
                marginal = Counter()
                for out, prob in distribution.items():
                    marginal[out[:k]+out[k+1:]] += prob
                assert len(set(marginal.values())) == 1
                views.append(marginal)
            if proper[k] is None:
                proper[k] = views
            assert proper[k] == views
        tested += 1
    assert all(set(left).isdisjoint(right) for left, right in zip(*full, strict=True))
    print(f'Parity n={n}, modulus={modulus}: {tested} inputs, joint classes and all deletions.')


def tree_masks(n):
    """All recursive trees rooted at 0, one representative per labelling order."""
    count = 0
    for parents in product(*(range(j) for j in range(1, n))):
        pads = set()
        for masks in product(range(4), repeat=n-1):
            row = [0] * n
            for i, (p, s) in enumerate(zip(parents, masks, strict=True), 1):
                row[i] += s
                row[p] -= s
            assert sum(row) % 4 == 0
            pads.add(tuple(z % 4 for z in row[1:]))
        assert len(pads) == 4**(n-1)
        count += 1
    print(f'n={n}: zero-sum pad bijection for {count} recursive trees.')


def two_sources(u, v):
    """Compute unnormalized Bell and Hadamard amplitudes as Gaussian integers."""
    n = u + v + 1  # U, common lab, V
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    full = [None, None]
    partial = [None] * n
    for x in product((0, 1), repeat=n):
        if sum(x) % 2:
            continue
        f = sum(x) // 2 % 2
        table = Counter()
        for pads in product(range(4), repeat=v):
            left = sum(x[:u+1]) - sum(pads)
            right = sum(x[u+1:]) + sum(pads)
            m = tuple((a + b) % 2 for a, b in zip(x[u+1:], pads, strict=True))
            for p in range(2):
                for q in product((0, 1), repeat=n):
                    re = im = 0
                    for a, b in product((0, 1), repeat=2):
                        if a ^ b != p:
                            continue
                        exponent = a * left + b * right
                        # The common lab's Bell sign depends on a as well.
                        sign = (-1)**(a * sum(q[:u+1]) + b * sum(q[u+1:]))
                        dr, di = roots[exponent % 4]
                        re += sign * dr
                        im += sign * di
                    weight = re**2 + im**2
                    if weight:
                        assert (sum(q) + p * sum(m)) % 2 == f
                        record = (q[:u] + ((p, q[u]),)
                                  + tuple(zip(m, q[u+1:], strict=True)))
                        table[record] += weight
        # Two GHZ preparations, n-1 Hadamards, Bell projection and v masks.
        assert sum(table.values()) == (1 << (2 + n + 2*v))
        assert len(table) == 2**(n+v) and len(set(table.values())) == 1
        if full[f] is None:
            full[f] = table
        assert full[f] == table
        for i in range(n):
            deletion = Counter()
            for y, weight in table.items():
                deletion[y[:i] + y[i+1:]] += weight
            if partial[i] is None:
                partial[i] = deletion
            assert partial[i] == deletion and len(set(deletion.values())) == 1
    assert set(full[0]).isdisjoint(full[1])
    print(f'n={n}: sources of sizes {u+1} and {v+1}, {n+v+1} bits. All marginals.')


def join_sources(k, links):
    """Exact amplitudes for a root of size k followed by (connector, new count).

    Enumerate all initial GHZ branches independently. Each lab's actual
    joint basis determines its p labels, and its local q determines a sign.
    """
    roots = (1, 1j, -1, -1j)  # integer real and imaginary components of magnitude at most two
    first = [0]*k
    child = [[] for _ in first]
    for j, (connector, new) in enumerate(links, 1):
        assert 0 <= connector < len(first) and 0 < new < k
        first += [j]*new
        child[connector].append(j-1)
        child.extend([] for _ in range(new))
    ell, n = 1+len(links), len(first)
    branches = []
    for c in product(range(2), repeat=ell):
        local = tuple(c[j] for j in first)
        p = tuple(local[connector] ^ c[j+1] for j, (connector, _) in enumerate(links))
        branches.append((local, p))

    # Phases in a single GHZ source depend only on the sum over its new
    # senders. Keep the root sum and all nonroot pads, counting multiplicity.
    pads = Counter()
    for tail in product(range(4), repeat=n-1):
        pad = ((-sum(tail)) % 4,) + tail
        pads[(sum(pad[:k]) % 4, *pad[k:])] += 1
    assert len(pads) == 4**(n-k) and set(pads.values()) == {4**(k-1)}
    full = [None, None]
    partial = [None]*n
    for x in product(range(2), repeat=n):
        if sum(x) % 2:
            continue
        f = sum(x)//2 % 2
        table = Counter()
        for row, copies in pads.items():
            tail = tuple((a+b) % 4 for a, b in zip(x[k:], row[1:], strict=True))
            y = ((sum(x[:k])+row[0]) % 4,) + (0,)*(k-1) + tail
            phases = [(local, p, roots[dot(local, y) % 4]) for local, p in branches]
            for q in product(range(2), repeat=n):
                amplitudes = Counter()
                for local, p, phase in phases:
                    amplitudes[p] += phase * (-1)**dot(local, q)
                for p, amp in amplitudes.items():
                    weight = amp.real**2 + amp.imag**2
                    if not weight:
                        continue
                    assert weight == 4
                    path = [0]
                    for j, (connector, _) in enumerate(links):
                        path.append(path[first[connector]] ^ p[j])
                    correction = sum(path[first[i]] * (y[i] % 2) for i in range(k, n))
                    assert (sum(q)+correction) % 2 == f
                    message = tuple((q[i],) + tuple(p[j] for j in child[i])
                                    + ((y[i] % 2,) if i >= k else ()) for i in range(n))
                    table[message] += int(weight)*copies
        bits = 2*n - k + ell - 1
        assert sum(map(len, next(iter(table)))) == bits
        assert sum(table.values()) == 2**(ell+n) * 4**(n-1)
        assert len(table) == 2**(bits-1) and len(set(table.values())) == 1
        if full[f] is None:
            full[f] = table
        assert full[f] == table
        for i in range(n):
            deletion = Counter()
            for y, weight in table.items():
                deletion[y[:i] + y[i+1:]] += weight
            if partial[i] is None:
                partial[i] = deletion
            assert partial[i] == deletion and len(set(deletion.values())) == 1
    assert set(full[0]).isdisjoint(full[1])
    print(f'Joined sources, root {k}, additions {links}, {bits} bits. All laws and deletions.')


def three_senders():
    """Without the deletion requirements one bit each suffices classically."""
    supports = {}
    for x in [0, 3, 5, 6]:
        counts = Counter((x & mask) ^ t for mask in [3, 5, 6] for t in [0, 7])
        assert set(counts) == ({0, 7} if x == 0 else set(range(1, 7)))
        assert len(set(counts.values())) == 1
        supports[x] = counts
    assert supports[3] == supports[5] == supports[6]
    assert {v // 2 for v in supports[0]} != {v // 2 for v in supports[3]}
    # A free decoder on two binary coordinates is forced to alternate by
    # the two deletion conditions, for each fixed remaining tuple.
    for table in product(range(2), repeat=4):
        if all(table[i] != table[i ^ bit] for i in range(4) for bit in [1, 2]):
            assert all(table[i] == (table[0] ^ (i // 2) ^ (i % 2)) for i in range(4))
    # Freeze the coins. No two local bit functions and arbitrary function
    # of the remaining sender's input can XOR to the promised answer.
    inputs = [(0,0,0), (0,1,1), (1,0,1), (1,1,0)]
    for a0, a1, b0, b1, c0, c1 in product(range(2), repeat=6):
        assert any(((a0,a1)[x] ^ (b0,b1)[y] ^ (c0,c1)[z]) != (x+y+z)//2
                   for x,y,z in inputs)
    print('Three senders: unrestricted full reader, forced XOR and 64 local tables.')


if __name__ == '__main__':
    three_senders()
    for n in range(3, 7):
        parity_records(n, 2)
    for n in [3, 4]:
        parity_records(n, 4)
    for n in range(3, 7):
        tree_masks(n)
        for v in range(1, (n-1)//2+1):
            two_sources(n-1-v, v)
    join_sources(3, [(2, 2)])         # two triples, eight bits
    join_sources(3, [(2, 1), (3, 1)])  # triple and two pairs, nine bits
    join_sources(4, [(3, 1), (4, 1)])  # chain
    join_sources(4, [(3, 1), (3, 1)])  # one lab joins three sources
    join_sources(4, [(1, 1), (2, 1)])  # two different labs join sources
    edges = orthogonality()
    allowed = [(x,y) for x,y in product(range(18), repeat=2)
               if x == y or (x,y) in edges or (y,x) in edges]
    assert len(allowed) == 144
    check(allowed, 5, classical)
    check(allowed, 4, quantum)
