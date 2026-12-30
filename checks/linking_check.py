"""Exact binary examples for LINKING.md. No optimization over general POVMs."""
from itertools import combinations, product
from random import Random

# Interleave X and Z at successive qubits, least significant pair first.
X, Z, Y = 1, 2, 3


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def space(rows):
    members = [0]
    for row in rows:
        members += [x ^ row for x in members]
    return members


def dual(a):
    low = ((1 << (a.bit_length() + a.bit_length() % 2)) - 1) // 3
    return ((a & low) << 1) | ((a >> 1) & low)


def commutes(a, b):
    return (dual(a) & b).bit_count() % 2 == 0


def project(rows, a):
    """Measure a Pauli and keep the measured coordinate in a pure state."""
    b = next((x for x in rows if not commutes(a, x)), None)
    if b is None:
        return rows
    return [a] + [x if commutes(a, x) else x ^ b for x in rows if x != b]


def graph(n, edges):
    rows = [X << (2*i) for i in range(n)]
    for i, j in edges:
        rows[i] |= Z << (2*j)
        rows[j] |= Z << (2*i)
    return rows


def entropy(rows, mask):
    # Project the pure stabilizer onto all Pauli coordinates on this side.
    return rank(x & mask for x in rows) - mask.bit_count() // 2


def units(n):
    return [3 << (2*i) for i in range(n)]


def submasks(mask):
    value = mask
    while value:
        yield value
        value = (value-1) & mask
    yield 0


def four_terminals():
    """Compare all directions and the explicit two-copy basis on every graph."""
    h, a, b, c, d = units(5)
    sides = [a, b, c, d, a+b, a+c, a+d]
    edges = list(combinations(range(5), 2))
    pentagon = graph(5, [(i, (i+1) % 5) for i in range(5)])
    fail = 0
    for mask in range(1 << len(edges)):
        rows = graph(5, [e for i, e in enumerate(edges) if mask >> i & 1])
        bounds = [min(entropy(rows, side), entropy(rows, side+h)) for side in sides]
        one = [[entropy(project(rows, op), side) for side in sides]
               for op in (X, Y, Z)]
        if rows == pentagon:
            print("pentagon X, Y, Z for ab, ac, ad:", [x[4:] for x in one])
            assert bounds == [1, 1, 1, 1, 2, 2, 2]
            assert {tuple(x[4:]) for x in one} == {(1, 2, 2), (2, 1, 2), (2, 2, 1)}
        for i, j in combinations(range(4, 7), 2):
            assert any(all(row[k] == bounds[k] for k in (0, 1, 2, 3, i, j)) for row in one)
        fail += bounds not in one

        # The two-copy commuting directions have no common Pauli axis
        # between the copies. Use the same basis on all 1024 graphs.
        twice = rows + [x << 10 for x in rows]
        twice = project(project(twice, X | (Z << 10)), Z | (Y << 10))
        for side, target in zip(sides, bounds):
            assert entropy(twice, side | (side << 10)) == 2*target
    assert fail == 132
    return fail


def two_qubits():
    """Universal measurement for one helper of size m=2, on four copies."""
    # F_16 in the polynomial basis modulo t^4+t+1.
    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x = (x << 1) ^ (19 if x & 8 else 0)
            y >>= 1
        return result

    def square(x):
        return mul(x, x)

    def trace(x):
        y = x ^ square(x)
        return y ^ square(square(y))

    # Use an orthonormal basis to convert field elements to physical columns.
    basis = next(a for a in combinations(range(1, 16), 4)
                 if all(trace(mul(x, y)) == int(x == y) for x, y in product(a, repeat=2)))
    for g in product([1], range(2, 16), range(2, 16), range(2, 16)):
        if rank(g) < 4:
            continue
        if not (mul(g[0], square(g[1])) ^ mul(g[1], square(g[0])) ^
                mul(g[2], square(g[3])) ^ mul(g[3], square(g[2]))):
            break
    else:
        raise AssertionError('missing evaluation vector')
    # F_16-linear combinations of g and its Frobenius conjugate.
    rows = []
    for generator in [g, tuple(map(square, g))]:
        for a in basis:
            rows.append(sum(trace(mul(mul(x, a), b)) << (i + 4*j)
                            for i, x in enumerate(generator) for j, b in enumerate(basis)))
    assert rank(rows) == 8
    assert all(commutes(x, y) for x, y in combinations(rows, 2))
    assert min(rank((x >> (4*j)) & 15 for j in range(4)) for x in space(rows)[1:]) == 3
    return g


def tower():
    """All graph states on two possible helpers and three further labs."""
    # With bits in order of copies, M=[[0,1],[1,1]] acts as a root
    # of t^2+t+1 in F_4; use diag(M,M) then [[0,M],[M,I]].
    matrices = [(2, 3, 8, 12), (8, 12, 6, 11)]
    ops = [[(X << (10*j+2*i)) | sum(Z << (10*a+2*i) for a in range(4) if v >> a & 1)
            for j, v in enumerate(matrix)] for i, matrix in enumerate(matrices)]
    for rows in ops:
        assert all(commutes(x, y) for x, y in combinations(rows, 2))
    edges = list(combinations(range(5), 2))
    count = 0
    for mask in range(1 << len(edges)):
        single = graph(5, [e for i, e in enumerate(edges) if mask >> i & 1])
        four = [x << (10*j) for j in range(4) for x in single]
        sides = [sum(z for i, z in enumerate(units(5)) if k >> i & 1) for k in range(32)]
        values = [entropy(single, s) for s in sides]
        for help_mask in [1, 2, 3]:
            rows = four
            for i in range(2):
                if help_mask >> i & 1:
                    for op in ops[i]:
                        rows = project(rows, op)
            # One orientation per split. Lab 4 always remains a terminal.
            for a in range(1, 16):
                if a & help_mask:
                    continue
                target = min(values[a+u] for u in submasks(help_mask))
                assert entropy(rows, sum(sides[a] << (10*j) for j in range(4))) == 4*target
                count += 1
    return count


def compatible(x, y):
    return any(a & ~c == 0 and d & ~b == 0
               for (a, b), (c, d) in product([x, x[::-1]], [y, y[::-1]]))


def vary_terminals():
    """At each step find a safe line directly, by recomputing all entropies."""
    rng = Random(97041)
    labs = [0b11, 0b111100, 3 << 6, 3 << 8, 3 << 10, 3 << 12]
    n = len(labs)
    edges = list(combinations(range(7), 2))
    splits = [(a, b) for a in range(1, 1 << n)
              for b in range(1, a) if a & b == 0]

    def mask(u):
        return sum(labs[i] for i in range(n) if u >> i & 1)

    allowed = {z: [mask(z[0]+u) for u in submasks((1 << n)-1-z[0]-z[1])]
               for z in splits}

    def tests(requests):
        for i in range(n):
            helping = [z for z in requests if not (z[0] | z[1]) >> i & 1]
            for triple in combinations(helping, 3):
                if not any(compatible(x, y) for x, y in combinations(triple, 2)):
                    return False
        return True

    count = 0
    for _ in range(100):
        state = graph(7, [e for e in edges if rng.randrange(2)])
        # Use lists with differing helpers and no forbidden triple at a helper.
        family = []
        for z in rng.sample(splits, 24):
            if tests(family+[z]):
                family.append(z)
        states = {z: state for z in family}
        target = {z: min(entropy(state, side) for side in allowed[z]) for z in family}
        for i in rng.sample(range(n), n):
            helping = [z for z in family if not (z[0] | z[1]) >> i & 1]
            chosen = []
            for _ in range(labs[i].bit_count()//2):
                for op in submasks(labs[i]):
                    if op in space(chosen) or not all(commutes(x, op) for x in chosen):
                        continue
                    new = {z: project(states[z], op) for z in helping}
                    if all(min(entropy(new[z], w) for w in allowed[z]) == target[z]
                           for z in helping):
                        states.update(new)
                        chosen.append(op)
                        break
                else:
                    raise AssertionError((state, family, i, chosen))
        for z, rows in states.items():
            assert entropy(rows, mask(z[0])) == target[z]
            count += 1
    return count
def matching_instance(k):
    """Build the commuting generators and an explicit Lagrangian extension."""
    b = k + k % 2
    # Terminals are 0,...,k and receiving pairs have the form {0,j}.
    terminals = (1 << (k+1))-1
    local = units(b)
    helpers = sum(local)
    coordinates = [0]*(k+1)
    qubits = b

    def fresh(allowed):
        nonlocal qubits
        index = (allowed & -allowed).bit_length()-1
        assert index >= 0
        position = 1 << (2*qubits)
        qubits += 1
        coordinates[index] |= 3*position
        return position

    records = []
    required = []
    for a in range(k):
        team = 1 | (2 << a)
        if a < b-1:
            pairs = [(b-1, a)] + [((a+t) % (b-1), (a-t) % (b-1))
                                  for t in range(1, b//2)]
            rows = [op*((1 << (2*i)) + (1 << (2*h))) for i, h in pairs for op in (X, Z)]
        else:
            rows = [Z << (2*i) for i in range(b)]
        # Over F_2 these particular spaces are equal to their perpendiculars.
        assert rank(rows) == b and all(commutes(x, y) for x, y in combinations(rows, 2))
        for side in [team, terminals ^ team]:
            records.extend((x, side) for x in rows)
            required.append((side, rows))
    records.extend((1 << i, terminals) for i in range(2*b))
    # Give each generator a unique X coordinate. For each anticommuting
    # pair add one fresh overlap coordinate carrying X and Z.
    tags = [fresh(side) for _, side in records]
    generators = [x+tag for (x, _), tag in zip(records, tags)]
    for i, j in combinations(range(len(records)), 2):
        x, left = records[i]
        y, right = records[j]
        if not commutes(x, y):
            bit = fresh(left & right)
            generators[i] |= bit
            generators[j] |= 2*bit
    # Finish with Z-only rows on the remaining coordinates, correcting
    # anticommutation with a Z at the corresponding unique tag.
    extension = []
    for i in range(qubits):
        if 1 << (2*i) in tags:
            continue
        op = Z << (2*i)
        extension.append(op + sum(2*t for t, x in zip(tags, generators) if not commutes(x, op)))
    state = generators + extension
    assert rank(state) == qubits and all(commutes(x, y) for x, y in combinations(state, 2))
    assert entropy(state, helpers) == b
    for side, rows in required:
        mask = sum(pos for j, pos in enumerate(coordinates) if side >> j & 1)
        d = entropy(state, mask)
        for subset in submasks((1 << b)-1):
            u = sum(t for i, t in enumerate(local) if subset >> i & 1)
            intersection = b-rank(x & ~u for x in rows)
            cost = entropy(state, mask+u)
            assert cost == d + subset.bit_count() - intersection
            assert cost >= d
    return qubits


def cycle(m):
    """Contract the actual Bell bras around a cycle. Omit common scalars."""
    total = 0
    for active in range(1 << (m-1)):
        # Outcomes at the two input Bell measurements flank the m-1 words.
        # A Bell outcome (s,t) imposes left+right=s and phase t*left.
        # Active labs project on Z=s at left and X=t at right.
        weights = [0]*4
        for words in product(range(4), repeat=m+1):
            s = [x & 1 for x in words]
            t = [x >> 1 for x in words]
            left = next((i for i in range(1, m) if active >> (i-1) & 1), None)
            right = next((i for i in reversed(range(1, m)) if active >> (i-1) & 1), None)
            if active:
                u = sum(s[:left+1]) % 2
                v = sum(t[right:]) % 2
            else:
                u, v = sum(t) % 2, sum(s) % 2
            row = [0]*4
            for edge in range(1 << m):
                x = (edge & 1) ^ s[0]
                y = (edge >> (m-1)) ^ s[m]
                phase = t[0]*x + t[m]*y
                for i in range(1, m):
                    f = (edge >> (i-1)) & 1
                    g = (edge >> i) & 1
                    on = (active >> (i-1)) & 1
                    if s[i] != (f if on else f ^ g):
                        break
                    phase += t[i]*(g if on else f)
                else:
                    # At 0 first apply |xz> -> (-1)^(xz) |x>|X_z>.
                    for z in (0, 1):
                        row[2*x+z] += (-1)**(phase+z*(x+y))
            if active:
                assert all(x == 0 for i, x in enumerate(row) if i != 2*u+v)
            else:
                assert row == [row[0]*(-1)**(u*a+v*b) for a, b in product((0, 1), repeat=2)]
            weights[2*u+v] += sum(x*x for x in row)
            total += 1
        # m Bell sources, m+1 local factors of 1/sqrt(2) for every
        # setting, one input Hadamard.
        assert weights == [1 << (2*m+2)]*4
    return total


if __name__ == '__main__':
    print("five-vertex graphs failing at least one of the seven cuts for each Pauli:", four_terminals())
    print("varying terminal requests in 100 lists:", vary_terminals())
    print("qubits in the three- and four-split constructions:", [matching_instance(k) for k in [3, 4]])
    print("four-copy evaluation vector:", two_qubits())
    print("two-helper cuts on four copies:", tower())
    print("cycle records:", sum(cycle(m) for m in [3, 4, 5]))
