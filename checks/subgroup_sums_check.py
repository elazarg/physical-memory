"""Finite tests for SUBGROUP-SUMS.md. Only integer arithmetic is used.

Compare the extension problem with independently enumerated orbits of
character lifts. Check the two classical length formulas, and determine
all optimal pair partitions on two copies for three senders.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import lcm


def subgroups(elements, zero, add):
    """Close each known subgroup under one extra translation."""
    initial = frozenset([zero])
    seen = {initial}
    stack = [initial]
    while stack:
        current = stack.pop()
        yield current
        for x in elements - current:
            generated = set(current)
            shift = x
            while shift != zero:
                generated.update(add(shift, t) for t in current)
                shift = add(shift, x)
            larger = frozenset(generated)
            if larger not in seen:
                seen.add(larger)
                stack.append(larger)


def group_tests(orders):
    A = frozenset(product(*(range(m) for m in orders)))
    zero = (0,)*len(orders)
    period = lcm(*orders)

    def combine(x, y, sign=1):
        return tuple((u + sign*v) % m for u,v,m in zip(x, y, orders))

    def phases(x, H):
        return tuple(sum(a*b*(period//m) for a,b,m in zip(x, h, orders)) % period
                     for h in sorted(H))

    def extension(H, L):
        # Images of generators determine a homomorphism to H/L.
        representatives = sorted({min(combine(h, a) for a in L) for h in H})
        options = [[t for t in representatives
                    if tuple(m*u % k for u,k in zip(t, orders)) in L]
                   for m in orders]
        for images in product(*options):
            def apply(h):
                return tuple(sum(a*b for a,b in zip(h, col)) % m
                             for col,m in zip(zip(*images), orders))

            if all(combine(apply(h), h, -1) in L for h in H):
                return True
        return False

    def orbit_sizes(H):
        # Character values are exponents modulo the exponent of A.
        lifts = {}
        for x in A:
            lifts.setdefault(phases(x, H), []).append(x)
        chars = sorted(lifts)
        assert len(chars) == len(H) and zero in lifts[chars[0]]
        shifts = [[chars.index(tuple((a+b) % period for a,b in zip(chi, eta)))
                   for chi in chars] for eta in chars]
        unused = {(zero,) + tail for tail in product(*(lifts[ch] for ch in chars[1:]))}
        assert len(unused) == (len(A)//len(H))**(len(H)-1)
        while unused:
            row = next(iter(unused))
            orbit = {tuple(combine(row[k], row[j], -1) for k in cols)
                     for j,cols in enumerate(shifts)}
            assert row in orbit and orbit <= unused
            unused.difference_update(orbit)
            yield len(orbit)

    examples = Counter()
    for H in subgroups(A, zero, combine):
        if len(H) > 8:
            continue
        sizes = [len(L) for L in subgroups(H, zero, combine) if extension(H, L)]
        d = min(sizes)
        orbits = Counter(orbit_sizes(H))
        assert min(orbits) == d and all(s % d == 0 for s in orbits)
        assert len(H) % d == 0
        if orders == (2, 8) and H == {(0,0), (1,2), (0,4), (1,6)}:
            assert d == 2
        if orders == (4, 4) and all(x % 2 == y % 2 == 0 for x,y in H):
            assert d == len(H)
        examples[len(A), len(H), d] += 1
    return examples


def floor_log(x, base):
    k = 0
    while x >= base:
        x //= base
        k += 1
    return k


def classical_scalar():
    def decode(q, R, widths):
        # Enumerate the possible sets of sums for all joint messages.
        # Repeated copies of the same set are irrelevant to correctness.
        N = q*R
        previous = {frozenset([0])}
        for i,w in enumerate(widths):
            blocks = [range(int(i == 0)+j, int(i == 0)+j+w) for j in range(0,N,w)]
            previous = {frozenset((x+y) % N for x in old for y in block)
                        for old in previous for block in blocks}
        promised = set(range(0, N, R))
        answers = [s & promised for s in previous]
        assert all(len(a) <= 1 for a in answers)
        assert set().union(*answers) == promised

    total = tested = 0
    for p,e,h in product([2,3,5], [1,2], range(5)):
        q, R = p**e, p**h
        for n in range(3,8):
            optimum = n*(e+h)
            for bits in combinations_with_replacement(range(e+h+1), n):
                widths = [p**(e+h-b) for b in bits]
                total += 1
                if sum(widths[:-1]) > R+n-2:
                    continue
                assert min(bits) >= e
                optimum = min(optimum, sum(bits))
                if q*R <= 18:
                    decode(q, R, widths)
                    tested += 1
            exponent = floor_log((R+n-2)//(n-1), p)
            w = p**exponent
            t = (R+n-2-(n-1)*w)//((p-1)*w)
            assert optimum == n*(e+h-exponent)-t
        for factor in range(1,18):
            if factor % p == 0:
                continue
            for k in range(q):
                value = (factor*k*R*pow(factor,-1,q*R)) % (q*R)
                assert value == k*R
    print(total, 'scalar length lists and', tested, 'interval decoders.')


def vector_budget():
    @lru_cache(None)
    def largest(n, low, total):
        # Largest total saving on n ordered sites subject to a budget
        # on these n sites, each of which saves at least low.
        if n == 0:
            return 0
        return max(first + largest(n-1, first, total-first)
                   for first in range(low, total//n+1))

    checks = 0
    for n,r in product(range(3,11), range(1,15)):
        optimum = max(t + largest(n-1, t, r) for t in range(r//(n-1)+1))
        assert optimum == r+r//(n-1)
        for savings in combinations_with_replacement(range(r+1), n):
            if sum(savings[1:]) <= r:
                t = min(savings)
                used = (n-1)*t + sum(v-t for v in savings)
                assert used <= r and sum(savings) <= optimum
                checks += 1
            # Sorted lists with a larger first coordinate are infeasible too.
            if savings[0]*(n-1) > r:
                break
    print(checks, 'feasible vector lengths using repeated and separate blocks.')


def inversion_pairs():
    """Enumerate correct optimal deterministic pairings for three senders.

    At each sender the possible nonzero differences mod two must be
    disjoint from those at each other sender (injectivity of proper cell
    sums). There are three differences, so each sender uses a fixed one.
    Test all the pairings with this property, first screening by necessary
    invariance of partner minus input on each reduction fiber.
    """
    A = list(product(range(4), repeat=2))
    V = list(product(range(2), repeat=2))

    def add(x, y, sign=1):
        return tuple((a+sign*b) % 4 for a,b in zip(x, y))

    def reduce(x):
        return tuple(a % 2 for a in x)

    fibers = {r: [x for x in A if reduce(x) == r] for r in V}

    def matching(difference):
        pairs = [(r, reduce(add(r, difference))) for r in V
                 if r < reduce(add(r, difference))]
        assert len(pairs) == 2
        options = [list(permutations(fibers[y])) for x,y in pairs]
        for chosen in product(*options):
            partner = {}
            for (start,_), order in zip(pairs, chosen):
                for x,y in zip(fibers[start], order):
                    partner[x], partner[y] = y,x
            shifts = {r: {add(partner[x],x,-1) for x in fibers[r]} for r in V}
            if all(len(values)==1 for values in shifts.values()):
                yield partner, {r: next(iter(vals)) for r,vals in shifts.items()}

    candidates = {d: list(matching(d)) for d in V[1:]}
    assert all(len(t) == 16 for t in candidates.values())
    count = 0
    for differences in permutations(V[1:]):
        for trial in product(*(candidates[d] for d in differences)):
            (p,f), (q,g), (s,h) = trial
            if any(add(add(f[x],g[y]),h[reduce(add(x,y))]) != V[0]
                   for x,y in product(V, repeat=2)):
                continue
            assert all(pair[x] == add(pair[V[0]], x, -1)
                       for pair in [p,q,s] for x in A)
            count += 1
    assert count == 96
    print(count, 'optimal triple pairings up to names of the words.')

    # Enumerate all inputs after uniform masking for one block. Each valid
    # input of a given sum is equally likely, regardless of the input before
    # masking. The full answer classes and all deletions are checked exactly.
    constants = [(1,0),(0,1),(3,3)]
    laws = {h: Counter() for h in fibers[V[0]]}
    for x in product(A, repeat=3):
        total = add(add(x[0],x[1]),x[2])
        if total in laws:
            words = tuple(min(a,add(c,a,-1)) for a,c in zip(x,constants))
            laws[total][words] += 1
    assert len(set().union(*laws.values())) == sum(map(len,laws.values())) == 8**3
    for law in laws.values():
        assert set(law.values()) == {2}
    for i in range(3):
        projected = []
        for law in laws.values():
            counts = Counter()
            for words,amount in law.items():
                counts[words[:i]+words[i+1:]] += amount
            projected.append(counts)
        assert all(c == projected[0] for c in projected)
        assert set(projected[0].values()) == {4}
    print('1024 masked inputs, 512 full records, all three deletion laws.')


def five_cycle():
    """Check the Gram change of basis and reduced operators of the example."""
    change = [0, 6, 5, 3, 7, 1, 2, 4]
    assert len(set(change)) == 8

    def swap(x):
        return (x >> 1 & 1) | ((x & 1) << 1)

    for x,y in product(range(8), repeat=2):
        assert change[x^y] == change[x]^change[y]
        assert (change[x] & change[y]).bit_count()%2 == (
            x & (swap(y) | (y & 4))).bit_count()%2

    def dot(x, y):
        return (x & y).bit_count()%2

    # The local Pauli commutation test rules out every permutation.
    assert not any(all(dot(x,y) == dot(f[x],swap(f[y]))
                       for x,y in product(range(4), repeat=2))
                   for f in permutations(range(4)))
    for matrix in [lambda x: x, swap]:
        def sign(x):
            return (-1)**sum(dot(a,matrix(b)) for a,b in zip(x,x[1:]+x[:1]))

        # Multiply the three-site density by 4^5. Cyclic symmetry covers
        # all five triples. All sums are signed integers.
        triple = list(product(range(4), repeat=3))
        table = {x: tuple(sign(x + t) for t in product(range(4), repeat=2))
                 for x in triple}
        for x,y in product(triple, repeat=2):
            value = sum(a*b for a,b in zip(table[x],table[y]))
            expected = 0 if x[::2] != y[::2] else (
                16 * (-1)**dot(x[0]^x[2],matrix(x[1]^y[1])))
            assert value == expected
    print('Five-cycle Gram congruence, both triple marginals and all label permutations.')


def short_senders():
    lists = 0
    for h in range(1,9):
        m = 2**h
        for bits in combinations_with_replacement(range(1,h+3), 3):
            full = sum(max(1,2*m//2**b)-1 for b in bits[:2]) <= m-1
            half = bits[0] >= 2 or bits[1] > h
            assert full == half
            lists += 1
    # Check the sign-change and sliding-window counts independently.
    for m in [2,4,8,16]:
        for start in product([1,-1], repeat=m):
            both = start + tuple(-s for s in start)
            windows = [both[i:i+m] for i in range(m)]
            assert len(set(windows)) == m
            assert sum(windows[1]) == sum(windows[0])-2*start[0]

    print(lists, 'three-sender budgets, all sign windows through M=16.')


def extra_symbol(m):
    """Half inputs. A single shared seed can prescribe a vector for each t."""
    alphabet = list(range(m+1))
    vectors = [v for v in product([1,-1], repeat=m+1) if len(set(v)) == 2]
    possible = {(y,t): set() for y,t in product(range(m), repeat=2)}
    for perm in permutations(alphabet):
        for bits in product([0,1], repeat=m):
            def sign(s):
                return (-1)**((s+m-1)//m + bits[(-s)%m])
            for t in range(m):
                row = [None]*(m+1)
                for z in range(m):
                    row[perm[z]] = sign(z+t)
                for spare in (1,-1):
                    row[perm[-1]] = spare
                    if len(set(row)) < 2:
                        continue
                    for y in range(m):
                        x = (-y-t)%m
                        possible[y,t].add((bits[x],perm[y],tuple(row)))
    for (y,t), records in possible.items():
        expected = (-1)**((y+t+m-1)//m)
        full = {(a,u,v) for a,u,v in product([0,1], alphabet, vectors)
                if (-1)**a*v[u] == expected}
        assert records == full
        for omitted in range(3):
            sets = [[0,1], alphabet, vectors]
            sets.pop(omitted)
            assert {w[:omitted]+w[omitted+1:] for w in records} == set(product(*sets))
    print('Extra-symbol supports at M =', m, 'with', len(vectors), 'last words.')


def balanced_law(m):
    """Count outcomes in equal units, including both spare-position choices."""
    alphabet = tuple(range(m+2))
    laws = {}
    projections = {}
    for t in range(2*m):
        tables = [Counter() for _ in range(m)]
        for injection in permutations(alphabet, m):
            spare = sorted(set(alphabet)-set(injection))
            for first in (1,-1):
                def sign(s):
                    return first*(-1)**(s%m + s//m)

                row = [None]*(m+2)
                for z,u in enumerate(injection):
                    row[u] = sign(z+t)
                options = [(a,b) for a,b in product([1,-1], repeat=2)
                           if a+b+sum(row[k] for k in injection)==0]
                assert len(options) in (1,2)
                for a,b in options:
                    row[spare[0]],row[spare[1]] = a,b
                    for y in range(m):
                        x = (-t-y)%m
                        s = (-x)%m
                        bit_sign = sign(s)*(-1)**((s+x)//m)
                        answer = (-1)**((x+t+y)//m)
                        assert bit_sign*row[injection[y]] == answer
                        tables[y][bit_sign,injection[y],tuple(row)] += 2//len(options)
        for y,law in enumerate(tables):
            answer = (-1)**((y+t+m-1)//m)
            assert laws.setdefault(answer, law) == law
            for i in range(3):
                counts = Counter()
                for words,weight in law.items():
                    counts[words[:i]+words[i+1:]] += weight
                assert projections.setdefault(i, counts) == counts
    assert laws.keys() == {-1,1} and not (laws[-1].keys() & laws[1].keys())
    print('All balanced-vector probabilities for M =', m, 'and', m+2, 'symbols.')


def phase_procedure():
    """Exact phases on the coherent branch, modulo a common scalar.

    Keep both the actual relative phases on the register and the reported
    Fourier shift. Collapse equivalent pairs at each recursion step. The
    independent dummy inputs contribute only scalars.
    """
    total = 0
    for orders, exponent in [((2,),8), ((3,),9), ((4,),8), ((2,2),4)]:
        Q = list(product(*(range(k) for k in orders)))
        size = len(Q)
        zero = (0,)*size
        shifts = [tuple(Q.index(tuple((a+b) % k for a,b,k in zip(z,u,orders)))
                        for z in Q) for u in Q]
        chars = [tuple(sum(a*b*(exponent//k) for a,b,k in zip(z,t,orders)) % exponent
                       for z in Q) for t in Q]

        def combine(x, y, sign=1):
            return tuple((a+sign*b) % exponent for a,b in zip(x,y))

        def move(x, u):
            return tuple((x[i]-x[u[0]]) % exponent for i in u)

        @lru_cache(None)
        def procedure(length, g):
            if not length:
                return frozenset([(g, zero)])
            if g in chars:
                return frozenset([(zero, combine(zero,g,-1))])
            outcomes = set()
            for u in shifts:
                remaining = combine(g, move(g,u), -1)
                corrections = procedure(length, remaining)
                for phase, error in procedure(length-1, g):
                    for fourier in chars:
                        first = combine(move(phase,u), fourier)
                        for second, correction in corrections:
                            actual = combine(first, second)
                            reported = combine(combine(error,fourier),correction)
                            outcomes.add((actual, reported))
            assert all(actual == combine(g, error) and error in chars
                       for actual,error in outcomes)
            return frozenset(outcomes)

        for tail in product(range(exponent), repeat=size-1):
            for length in range(1,4):
                rows = procedure(length, (0,)+tail)
                assert 1 <= len(rows) <= size
                total += 1
        procedure.cache_clear()
    print(total, 'path lengths and phase functions checked over all relative outcomes.')


def parity_tree():
    """A fork and a fork below a fork, checking all cumulative shifts."""
    for parents in [(0,0), (0,1,1), (0,0,2,2,3)]:
        for shifts in product(range(2), repeat=len(parents)):
            offsets = [0]
            for parent,u in zip(parents,shifts):
                offsets.append(offsets[parent]^u)
            for x in product(range(4), repeat=len(offsets)):
                unshifted = sum(x)
                measured = sum(a*(1-2*w) for a,w in zip(x,offsets))
                correction = sum((a%2)*w for a,w in zip(x,offsets))
                assert (measured + 2*correction - unshifted)%4 == 0
    print('All phase corrections on three branching trees.')


if __name__ == '__main__':
    counts = Counter()
    for orders in [(2,), (4,), (8,), (9,), (12,), (16,), (2,2), (2,4),
                   (2,8), (4,4), (2,2,2), (2,2,4)]:
        counts.update(group_tests(orders))
    print(counts.total(), 'subgroups checked by independent extension and orbit counts.')
    classical_scalar()
    vector_budget()
    inversion_pairs()
    short_senders()
    extra_symbol(2)
    extra_symbol(4)
    balanced_law(2)
    balanced_law(4)
    phase_procedure()
    parity_tree()
    five_cycle()
