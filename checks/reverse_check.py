"""Exact stationary replays for the repeated-write dimension tests in REVERSE.md."""
from fractions import Fraction
from itertools import combinations
from math import acos, isqrt, sqrt

from compact_check import SPACE, SPHERE
from ladder_check import simulate_intervals, tc

PAIRS = list(combinations(range(4), 2))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cos_bounds(n):
    """Enclose cos(n/1000) by consecutive Taylor sums. The tail alternates and shrinks."""
    assert 0 <= n <= 3141
    x = Fraction(n, 1000)
    term = total = 1
    for k in range(1, 12):
        term *= -x*x / (2*k*(2*k-1))
        total += term
    return total, total-term


def delay(a, b, sphere):
    """Quarter units in Euclidean space, milliradians on the sphere."""
    if a == b:
        return 0, 0
    if not sphere:
        n = 16*sum((x-y)**2 for x, y in zip(a, b, strict=True))
        return isqrt(n), isqrt(n-1)+1
    # Floating point only guesses a bracket. Check both endpoints over the rationals.
    p, q = dot(a, b), dot(a, a)*dot(b, b)
    if p < 0 and p*p == q:
        return 3141, 3142
    lo = int(1000*acos(p/sqrt(q)))
    scale = 10**12
    r = isqrt(q*scale**2)
    lower, upper = sorted((Fraction(p*scale, r), Fraction(p*scale, r+1)))
    assert cos_bounds(lo)[0] > upper and lower > cos_bounds(lo+1)[1]
    return lo, lo+1


def reverse(sphere=False):
    """All four singletons use first arrival. Reuse the 35-operation sites in reverse."""
    sites = SPHERE if sphere else SPACE
    owner = {(0, 1): 1, (0, 3): 0, (2, 3): 3}
    p = [sites[i] for i in (5, 6, 10, 4)]
    start = [0, 206, 0, 62] if sphere else [407, 422, 47, 390]
    pair = [p[1], sites[9], p[0], sites[7], sites[8], p[3]]
    first = [1685, 1245, 1750, 1455, 1460, 1465] if sphere else [489, 476, 494, 473, 477, 447]
    registers = {f'x{i}': p[i] for i in range(4)}
    registers.update({f'z{i}': sites[11+i] for i in range(4)})
    threads = [(p[i], [(t-1, f'Wz{i}1'), (t, f'Wx{i}1')]) for i, t in enumerate(start)]
    for ij, site, t in zip(PAIRS, pair, first, strict=True):
        own = owner.get(ij)
        reads = [i for i in ij if i != own]
        ops = [(t-len(reads)+k, f'Rx{i}1') for k, i in enumerate(reads)]
        ops += [(t+k, f'Wz{i}0') for k, i in enumerate(i for i in range(4) if i not in ij)]
        if own is None:
            threads.append((site, ops))
        else:
            assert site == p[own]
            threads[own][1].extend(ops)
    return threads, registers, {f'z{i}': 1 for i in range(4)}


def mixed(sphere=False, extra=False, final=False):
    """Reverse just 0. With extra=True the two writes to w give an unrelated landing."""
    assert not (extra and sphere)
    if sphere:
        p = [(-156, 25, -69), (-152, 181, -76), (66, -224, -46), (-69, -30, 82)]
        pair = [p[0], (25, -91, -157), (-205, 32, 182), (102, 51, -130),
                (-116, 245, 40), (124, -230, 111)]
        z = (270, 39, 81)
        start, first = [3, 41, -312, -522], [747, 1461, 1172, 1594, 952, 984]
        miss, late = [None, 2938, 2397, 2543], 7000
    else:
        p = [(25, 0, 0), (55, 55, 0), (0, -30, -50), (0, -30, 50)]
        pair = [p[0], (10, -10, -5), (10, -10, 5), (0, 15, -25), (0, 15, 25), (-15, -25, 0)]
        z = (-80, 20, 0)
        start, first = [212, 0, 86, 86], [254, 292, 292, 294, 298, 300]
        miss, late = [None, 418, 432, 432], 1000
    registers = {f'x{i}': p[i] for i in range(4)}
    registers.update({'z': z, 'y1': pair[0], 'y2': pair[1], 'y3': pair[2]})
    threads = [(p[0], [(start[0]-1, 'Wz1'), (start[0], 'Wx01')])]
    if extra:
        registers['w'] = (1000, 0, 0)
        threads[0][1].insert(0, (-500, 'Ww1'))
        writes = [(start[i]-delay(p[2], p[i], False)[0], f'Wx{i}1') for i in (1, 3, 2)]
        threads.append((p[2], [(-600, 'Ww1'), *writes]))
    else:
        threads.extend((p[i], [(start[i], f'Wx{i}1')]) for i in range(1, 4))
    for (i, j), site, t in zip(PAIRS, pair, first, strict=True):
        if (i, j) == (0, 1):
            threads[0][1].extend([(t-1, 'Rx11'), (t, 'Wy11')])
            continue
        ops = [(t-2, f'Rx{i}1'), (t-1, f'Rx{j}1')]
        if i == 0:
            ops.append((t, f'Wy{j}1'))
        else:
            k = 6-i-j
            m = miss[k]
            ops.extend([(t, 'Wz0'), (m-2, f'Ry{i}1'), (m-1, f'Ry{j}1'), (m, f'Rx{k}0')])
            if not final or (i, j) == (1, 2):
                ops.append((late, 'Rz1'))
            if extra:
                ops.append((late+1, 'Rw0'))
        threads.append((site, ops))
    return threads, registers, {'z': 1} if final else {}


def subset_paths(ev, values, final):
    """Check the proof from the operations and observations alone, without a placement."""
    n = len(ev)
    # Nodes i and n+i are issue and landing. Edges below are forced in every run.
    edges = [1 << i for i in range(2*n)]
    writes = {x: [i for i, (_, k, y) in enumerate(ev) if k == 'W' and x == y]
              for _, _, x in ev}

    def before(i, j):
        return i < j and ev[i][0] == ev[j][0]

    def one(x):
        w, = [i for i in writes[x] if values[i]]
        return w

    for i, (_, kind, x) in enumerate(ev):
        if i and before(i-1, i):
            edges[i-1] |= 1 << i
        if kind == 'W':
            edges[i] |= 1 << (n+i)
            if final.get(x) == 1 and not values[i]:
                edges[n+i] |= 1 << (n+one(x))
        elif values[i]:
            source = one(x)
            assert ev[source][0] != ev[i][0]
            edges[n+source] |= 1 << i
            # A pending zero would be forwarded. A visible zero must precede the one.
            for w in writes[x]:
                if before(w, i):
                    assert not values[w]
                    edges[n+w] |= 1 << (n+source)
        else:
            assert all(values[w] and ev[w][0] != ev[i][0] for w in writes[x])
    reach = tc(edges)

    def path(i, j):
        return bool(reach[i] & (1 << j))

    def misses(x):
        return [i for i, (_, k, y) in enumerate(ev) if k == 'R' and y == x and not values[i]]

    # Each missing signal follows from a missed landing or from first arrival.
    atoms, tops = [], []
    for k in range(4):
        x = f'x{k}'
        w = one(x)
        if misses(x):
            top, = misses(x)
            atom = n+w
        else:
            z = one(f'z{k}' if f'z{k}' in writes else 'z')
            assert before(z, w)
            atom, top = w, n+z
        assert not path(atom, top)
        atoms.append(atom)
        tops.append(top)
    # Find a pair event between the two atoms and the two complementary tops.
    for ij in PAIRS:
        assert any(all(path(atoms[k], q) if k in ij else path(q, tops[k]) for k in range(4))
                   for q in range(2*n)), ij
    if 'w' in writes:
        # Each atom is strictly after some w issue, and each top leads to a miss.
        assert len(writes['w']) == 2
        for atom in atoms:
            assert any(before(w, w+1) and path(w+1, atom) for w in writes['w'] if w+1 < n)
        for top in tops:
            assert any(path(top, r) for r in misses('w'))


def replay(program, sphere):
    threads, registers, final = program
    ev, t, values, bounds = [], [], [], []
    for i, (site, row) in enumerate(threads):
        assert all(a < b for (a, _), (b, _) in zip(row, row[1:]))
        for time, op in row:
            kind, reg, bit = op[0], op[1:-1], int(op[-1])
            assert kind in 'RW' and bit in (0, 1)
            ev.append((i, kind, reg))
            t.append(time)
            values.append(bit)
            lo, hi = delay(site, registers[reg], sphere)
            bounds.append((time+lo, time+hi) if kind == 'W' else (time-hi, time-lo))
    subset_paths(ev, values, final)
    rf, mo = simulate_intervals(ev, t, bounds)
    for r, w in rf.items():
        assert values[r] == (0 if w is None else values[w]), (ev[r], w)
    assert all(values[mo[x][-1]] == bit for x, bit in final.items())
    return len(ev)


def sizes():
    results = [(replay(mixed(s), s), replay(reverse(s), s)) for s in (False, True)]
    assert results[0] == results[1]
    return [results[0], tuple(replay(mixed(extra=True, final=f), False) for f in (False, True))]


if __name__ == '__main__':
    assert sizes() == [(34, 29), (39, 37)]
    print('Stationary replays verified with exact bounds. 34 / 29 on sphere and in 3-space, 39 / 37 in 3-space.')
