"""Finite certificates for WIDTHS.md. Vectors use bit zero for e_1."""
from itertools import combinations, product
from math import prod

from linking_check import rank, space


def subspaces(n, k):
    """Generate each binary k-space once, by reduced row echelon form."""
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p+1, n) if j not in pivots]
        for mask in range(1 << len(free)):
            rows = [1 << p for p in pivots]
            for bit, (i, j) in enumerate(free):
                if (mask >> bit) & 1:
                    rows[i] |= 1 << j
            yield rows


def mul(x, y):
    """F_8 in the basis 1,u,u^2 with u^3 = u+1."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (11 if x & 4 else 0)
        y >>= 1
    return z


def action(block, v):
    a, b, c, d = block
    x, y = v & 7, v >> 3
    return (mul(a, x) ^ mul(b, y)) | ((mul(c, x) ^ mul(d, y)) << 3)


def five_planes():
    """Check the width-six binary example both by sets and by ranks."""
    a, b, c = (0, 1, 6, 1), (5, 1, 3, 4), (4, 3, 4, 5)
    # First 6 bits are the top block, next 6 the bottom block.
    columns = []
    for v in range(64):
        w = action(c, v)
        columns.append(space([v, action(a, v), v << 6, action(b, v) << 6,
                              w | (w << 6)]))
    images = [{row[x] for row in columns} for x in range(32)]
    assert all(len(s) == 64 for s in images[1:])
    exceptional = {(1, 2), (4, 8), (5, 16), (10, 19)}
    drops = set()
    count = 0
    for x, y in combinations(range(1, 32), 2):
        if x ^ y > y:
            size = len(images[x] & images[y])
            assert size in (1, 64)
            if size == 64:
                drops.add((x, y))
            count += 1
    assert count == 155 and drops == exceptional
    planes = [set(space(pair)) for pair in exceptional]
    total = 0
    for k in range(6):
        for rows in subspaces(5, k):
            total += 1
            target = 1 if k == 2 and set(space(rows)) in planes else min(k, 2)
            assert rank(columns[1 << i][x] for x in rows for i in range(6)) == 6*target
    assert total == 374
    print("Binary width 6: all", total, "subspaces, 155 planes, exceptions", sorted(drops))


def quintic(columns):
    """All B for which each difference from a listed operator is invertible.

    On the first k input bits, values of B are in order 0,...,2^k-1.
    A conflict after extending by y must involve the new input bit.
    """
    a = space(columns)
    identity = list(range(32))
    shift = [x ^ y for x, y in enumerate(a)]
    ops = [[0]*32, identity]
    for v in (a, [a.index(x) for x in identity], [shift.index(x) for x in identity]):
        ops.extend((v, [x ^ y for x, y in enumerate(v)]))
    counts = [0]*6

    def extend(b, k):
        counts[k] += 1
        s = 1 << k
        if s == 32:
            assert all(len({l[x] ^ b[x] for x in identity}) == s for l in ops)
            assert len({a[b[x]] ^ b[a[x]] for x in identity}) < 32
            return
        excluded = {l[s+x] ^ z for l in ops for x, z in enumerate(b)}
        for y in range(32):
            if y not in excluded:
                extend(b + [y ^ z for z in b], k+1)

    extend([0], 0)
    return counts


def width_five():
    # Include all companion forms independently of the symmetry reduction.
    for c in (5, 9, 15, 23, 27, 29):
        counts = quintic((2, 4, 8, 16, c))
        assert counts == [1, 24, 420, 3950, 10608, 1140]
    print("Width 5: each irreducible companion gives", counts,
          "and no invertible commutator")
    for c in (12, 20):
        assert quintic((2, 3, 8, 16, c)) == [1, 28, 672, 6804, 16548, 0]


def invariant_spaces():
    """Q_2 + Q_2 over F_2 at width six. F_8^2, s=c=1, g=u."""
    a = (0, 1, 1, 1)
    b = (2, mul(2, 3) ^ 1, 1, 3)
    for block in (a, b):
        for x in range(64):
            y = action(block, x)
            assert action(block, y) == x ^ y
    checked = 0
    for k in (2, 4):
        for rows in subspaces(6, k):
            checked += 1
            assert rank(rows + [action(m, x) for m in (a, b) for x in rows]) > k
    assert checked == 1302
    print("Two quadratic actions: excluded", checked, "candidate invariant spaces")


def gaussian(n, k, q):
    return prod(q**(n-i)-1 for i in range(k)) // prod(q**(k-i)-1 for i in range(k))


def counts():
    for n, q in product(range(2, 15), (2, 3, 4, 5, 7, 8, 9, 11)):
        t = q**(n-1)
        mu = [(-1)**j * q**(j*(j-1)//2) for j in range(n)]
        for k in range(1, n):
            h = gaussian(n-2, k-1, q)
            s = sum(mu[j]*gaussian(n, j, q)*(t**(k-j)-1) for j in range(k))
            assert s + mu[k]*(t-1)*h == 0
        assert 2*gaussian(5, 2, q)+1 < q**9 and gaussian(9, 3, q) < q**20
    assert gaussian(9, 3, 2) == 788035


if __name__ == "__main__":
    five_planes()
    width_five()
    invariant_spaces()
    counts()
