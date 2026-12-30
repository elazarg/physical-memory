"""Finite cases of LOCAL-STATES.md, with no sampling or tolerance.

Certify the 16 orthogonal subspaces using exact reduction modulo a
prime. The commuting operators are checked in the Pauli algebra. The
Fourier calculations use integer multiples of the exact probabilities.
"""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

import numpy as np


def weight_coloring(n, hidden):
    size = hidden + 1
    for missing in combinations(range(n), hidden):
        mask = sum(1 << j for j in missing)
        projected = [set() for _ in range(size)]
        for word in range(1 << n):
            projected[word.bit_count() % size].add(word & ~mask)
        assert all(view == projected[0] for view in projected)
        assert len(projected[0]) == 1 << (n-hidden)


P = 1_000_003
assert all(P % k for k in range(2, isqrt(P)+1))


def reduced(a):
    """Eliminate over F_P, checking every pivot."""
    a = a.copy()
    n = len(a)
    for i in range(n):
        hits = np.flatnonzero(a[i:, i])
        if len(hits) == 0:
            raise ValueError(i)
        j = i + hits[0]
        a[[i,j]] = a[[j,i]]
        a[i] = a[i]*pow(int(a[i,i]), -1, P) % P
        col = a[:,i].copy()
        col[i] = 0
        a -= col[:,None]*a[i]
        a %= P
    return a


def seven():
    # Skew matrix built from a small multiplication table.
    n = 128
    a = np.array([[((i+1)*(j+1) % 131) * ((i>j)-(i<j)) for j in range(n)] for i in range(n)],
                 dtype=np.int64)
    identity = np.eye(n, dtype=np.int64)
    assert not np.any((a+a.T) % P)
    g = reduced(np.column_stack([(identity-a) % P, (identity+a) % P]))[:,n:]
    assert np.array_equal((g.T @ g) % P, identity)
    count = 0
    for m in range(16):
        subspace = g[:,8*m:8*m+8].reshape([2]*7 + [8])
        for obs in combinations(range(7), 5):
            rest = tuple(j for j in range(8) if j not in obs)
            # The reduced state has the rank of this 32 by 32 flattening.
            mat = subspace.transpose(obs+rest).reshape(32,32)
            reduced(mat)
            count += 1
    assert count == 336
    print(f'Seven qubits, 16 messages, {count} full-rank five-qubit projections.')


def parity(x):
    return x.bit_count() % 2


def transform(x, k):
    """Companion matrix of X^k + X + 1, with no zero or fixed direction."""
    return ((x << 1) & ((1 << k)-1)) ^ (3 if x >> (k-1) else 0)


def labels(k, c, q, x):
    """c classical and q quantum blocks, each with 2^k - 1 sites."""
    first = sum(parity(x & j) << (j-1) for j in range(1, 1 << k))
    second = sum(parity(transform(x, k) & j) << (j-1) for j in range(1, 1 << k))
    width = (1 << k)-1
    a = sum(second << (width*j) for j in range(c, c+q))
    b = sum(first << (width*j) for j in range(c+q))
    return a,b


def multiply(u, v):
    """i^r X^a Z^b, including the sign from moving Z past X."""
    r,a,b = u
    s,x,y = v
    return ((r+s+2*parity(b & x)) % 4, a ^ x, b ^ y)


def commuting_code(k, c, q):
    m = 1 << k
    n = (c+q)*(m-1)
    distance = (2*c+3*q)*(m//4)
    assert 4*(m-1)*distance == m*(2*c+3*q)*(m-1)
    gens = []
    for j in range(k):
        a,b = labels(k,c,q,1 << j)
        u = (parity(a & b),a,b)
        assert multiply(u,u) == (0,0,0)
        assert all(multiply(u,v) == multiply(v,u) for v in gens)
        gens.append(u)
    group = [(0,0,0)]
    for g in gens:
        group += [multiply(t,g) for t in group]
    for x,(_,a,b) in enumerate(group):
        assert (a,b) == labels(k,c,q,x)
        assert (a|b).bit_length() <= n
        assert (a|b).bit_count() == (distance if x else 0)
    for x,y in product(range(m), repeat=2):
        assert multiply(group[x],group[y]) == group[x ^ y]
    return group


def seven_projectors():
    group = commuting_code(3,0,1)
    for seen in combinations(range(7), 5):
        hidden = 127 ^ sum(1 << j for j in seen)
        assert all((a|b) & hidden for _,a,b in group[1:])
    # The projector of message i has coefficients signs[i] / 8.
    signs = [[(-1)**parity(i & j) for j in range(8)] for i in range(8)]
    for i,j,u in product(range(8), repeat=3):
        coeff = sum(signs[i][v] * signs[j][v ^ u] for v in range(8))
        assert coeff == (8*signs[i][u] if i == j else 0)
    assert all(sum(row[j] for row in signs) == 8*(j == 0) for j in range(8))
    print('Seven qubits, 8 orthogonal projectors with all five-qubit marginals equal.')


def fourier(labels_by_message, widths, required):
    """Input rows are scaled Pauli coefficients, indexed by binary labels."""
    dim = sum(widths)
    n = 1 << dim
    m = len(labels_by_message)
    assert all(len(r) == n and r[0] == labels_by_message[0][0] for r in labels_by_message)
    # Hilbert-Schmidt inner product in these orthogonal coordinates.
    for a,b in combinations(labels_by_message,2):
        assert sum(x*y for x,y in zip(a,b,strict=True)) == 0
    columns = list(zip(*labels_by_message,strict=True))
    denom = sum(sum(col)**2 for col in columns)
    coeff = [m*sum(x*x for x in col)-sum(col)**2 for col in columns]
    assert coeff[0] == 0
    coeff[0] = denom
    assert min(coeff) == 0 and sum(coeff) == m*denom
    weights = []
    for j in range(n):
        weight = 0
        for width in widths:
            weight += bool(j & ((1 << width)-1))
            j >>= width
        weights.append(weight)
    assert all(a == 0 for a,w in zip(coeff,weights,strict=True) if 0 < w <= required)
    # A sign per occupied slot is the transposition sign multiplied
    # by a character. Check both systems of inequalities.
    for h in range(n):
        for shadow in (False, True):
            assert sum((-1)**(parity(h & j)+shadow*weights[j])*v
                       for j,v in enumerate(coeff)) >= 0
    bound = m*sum(1-Fraction(1,1 << w) for w in widths)
    assert (m-1)*(required+1) <= bound
    # Shortening keeps the indicated fraction and the remaining distance.
    for drop in range(1 << len(widths)):
        mask = 0
        for j,w in enumerate(widths):
            if drop >> j & 1:
                mask |= ((1 << w)-1) << sum(widths[:j])
        kept = [a if not i & mask else 0 for i,a in enumerate(coeff)]
        assert (sum(kept) << mask.bit_count()) >= sum(coeff)
        for h in range(n):
            for shadow in (False, True):
                assert sum((-1)**(parity(h & j)+shadow*weights[j])*v
                           for j,v in enumerate(kept)) >= 0


def arrays():
    # Two disjoint distributions on the parity classes, biased first bit.
    rows = [[sum((1 if y & 1 else 3)*(-1)**parity(y & j)
                 for y in range(8) if parity(y) == m) for j in range(8)] for m in range(2)]
    fourier(rows, [1,1,1], 1)
    # A biased bit u selects one of two Bell states by phase u XOR m.
    # Nonzero coefficients on the two qubits are II, XX, YY, ZZ.
    rows = []
    for m in range(2):
        r = [0]*32
        for u,weight in enumerate((3,1)):
            phase = (-1)**(u ^ m)
            for h in (0,1):
                for j,value in enumerate((1,phase,-phase,1)):
                    r[h+2*j+8*j] += weight*value*(-1)**(h*u)
        rows.append(r)
    fourier(rows,[1,2,2],1)
    print('Fourier inequalities and all shortenings for biased classical and mixed examples.')


def mixed_families():
    """All downsets on four slots containing the empty set."""
    downsets = {(0,)}
    for i in range(4):
        downsets = {a+tuple(x+(1 << i) for x in b)
                    for a in downsets for b in downsets | {()} if set(b) <= set(a)}
    assert len(downsets) == 167
    for q in range(5):
        # Low four bits hold Z labels; extra bits hold X labels.
        size = 16 << q
        pairs = [((i & 15) | (i >> 4)) for i in range(size)]
        for family in downsets:
            bad = {i for i,mask in enumerate(pairs) if mask in family}
            space = [0]
            for i in range(1,size):
                if i in bad or any(i ^ j in bad for j in space):
                    continue
                if any(parity((i >> 4) & j) != parity((j >> 4) & i) for j in space):
                    continue
                space += [i ^ j for j in space]
            assert set(space) & bad == {0}
            assert len(space)**(2 if q else 1)*len(bad) >= size
            for seen in family:
                visible_q = (seen & ((1 << q)-1)).bit_count()
                hidden_q = q-visible_q
                hidden_c = 4-seen.bit_count()-hidden_q
                assert len(space) <= 1 << (hidden_c+min(q,2*hidden_q))
    print('Maximal commuting spaces and rank bounds in 835 families on four slots.')


def interpolation():
    """Binary extension fields. Test the universal polynomial construction."""
    for modulus in (7,11,19,37,67):
        size = 1 << (modulus.bit_length()-1)

        def mul(x,y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x >= size:
                    x ^= modulus
            return z

        inv = {x: next(y for y in range(1,size) if mul(x,y) == 1) for x in range(1,size)}
        for q in range(1,size//2+1):
            z = range(0,2*q,2)
            u = [mul(x,x ^ 1) for x in z]
            assert len(set(u)) == q
            w = []
            for j in range(q):
                t = 1
                for i in range(q):
                    if i != j:
                        t = mul(t, u[j] ^ u[i])
                w.append(inv[t])
            rows = [[1]*size]
            for k in range(1,q):
                rows.append([mul(x,t) for x,t in enumerate(rows[-1])])
            for f,g in combinations(rows,2):
                value = 0
                for x,y in zip(z,w,strict=True):
                    value ^= mul(y, mul(f[x],g[x+1]) ^ mul(g[x],f[x+1]))
                assert value == 0
            # Test all patterns of missing sites at small sizes.
            if size > 8:
                continue
            for mask in range(1 << (size-q)):
                hidden = [x for x in range(size)
                          if mask >> (x//2 if x < 2*q else x-q) & 1]
                k = min(len(hidden),q)
                square = [[r[x] for x in hidden[:k]] for r in rows[:k]]
                for col in range(k):
                    j = next(i for i in range(col,k) if square[i][col])
                    square[col],square[j] = square[j],square[col]
                    for i in range(col+1,k):
                        s = mul(square[i][col],inv[square[col][col]])
                        square[i] = [x ^ mul(y,s)
                                     for x,y in zip(square[i],square[col],strict=True)]
    print('Polynomial labels commute for the five field sizes 4 through 64.')


if __name__ == '__main__':
    for n in range(1,10):
        for d in range(n+1):
            weight_coloring(n,d)
    for k in range(3,9):
        for c,q in ((1,0),(0,1),(1,1),(1,2),(3,1)):
            commuting_code(k,c,q)
    print('Weight colorings through n=9 and 30 commuting families through k=8.')
    seven()
    seven_projectors()
    arrays()
    mixed_families()
    interpolation()
