"""Exact finite checks for the circular record problem.

Arithmetic is in F_4 with omega^2 = omega + 1. A column is a tuple
of field elements. Rank tests include windows crossing the origin.
"""
from functools import reduce
from itertools import product
from operator import xor


MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
BAR = (0, 1, 3, 2)
NZ = (1, 2, 3)


def add(x, y):
    return tuple(a ^ b for a,b in zip(x,y,strict=True))


def scale(s, v):
    return tuple(MUL[s][a] for a in v)


def dot(x, y):
    return reduce(xor, (MUL[a][b] for a,b in zip(x,y,strict=True)), 0)


def basis(k):
    return [tuple(int(i == j) for i in range(k)) for j in range(k)]


def orthogonal(cols):
    rows = list(zip(*cols, strict=True))
    return all(dot(x, tuple(BAR[t] for t in y)) == 0
               for x in rows for y in rows)


def independent(cols):
    pivots = {}
    for v in cols:
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = scale(BAR[v[i]], v)
                break
            v = add(v, scale(v[i], pivots[i]))
        else:
            return False
    return True


def windows(cols, k):
    return all(independent((cols+cols)[i:i+k]) for i in range(len(cols)))


def adjacent(n, b):
    """Systematic binary b by n matrix. Every b consecutive columns span."""
    assert 0 < b <= n
    if n == b:
        return basis(b)
    if n >= 2*b:
        return basis(b) + adjacent(n-b, b)
    # Dualize [I_(n-b) | A], then start at the identity block.
    a = adjacent(n, n-b)[n-b:]
    return basis(b) + list(zip(*a, strict=True))


def fourier():
    """All nine dense lines in dimension three and their two partners."""
    rays = [(1,i,j) for i,j in product(NZ, repeat=2)]
    for a in rays:
        others = [v for v in rays if dot(a, tuple(BAR[t] for t in v)) == 0]
        assert len(others) == 2
        for b in others:
            c = next(v for v in others if v != b)
            u = [a,b,c]
            for j,k in product(range(3), repeat=2):
                assert dot(u[j], tuple(BAR[t] for t in u[k])) == int(j == k)
            yield u


UNITARY = list(fourier())


def small_cases():
    # All quotient conditions on the pair step. The two coordinates
    # following the carry are the new directions.
    assert len(UNITARY) == 18
    for a,b,c,d,e in product(range(4), repeat=5):
        assert any(dot((0,1,a),u[0]) and dot((1,b,c),tuple(BAR[t] for t in u[0]))
                   and dot((d,e,1),u[2]) for u in UNITARY)
    # Left and right binary flags in the three initial directions.
    flags = list(product(range(2), repeat=3))
    for (a,b,c),(d,e,f) in product(flags,repeat=2):
        left = [(b,c,1),(a,1,0)]
        right = [(1,e,f),(0,1,d)]
        assert any(all(independent(block[:j] + left[:3-j])
                       and independent(block[-j:] + right[:3-j]) for j in (1,2,3))
                   for block in triples(*basis(3)))
    print('Checked 1024 pairs of quotient conditions and 64 pairs of binary flags.')


def triples(x, y, z):
    for s in (2,3):
        # Scale x,y,z by 1, omega, and either omega or omega squared.
        u,v = scale(2,y),scale(s,z)
        yield [add(x,u),add(u,v),add(add(x,u),v),add(x,v)]


def pairs(carry, x, y):
    for u in UNITARY:
        yield [add(add(carry,scale(a,x)), scale(b,y)) for _,a,b in u]


def insert(cols, b):
    """Grow one b-column basis into a block of length b+1."""
    assert b >= 2 and len(cols) >= 2*b
    source, rest = cols[:b],cols[b:]
    before = rest[-b:]
    after = rest[:b]
    assigned = []
    carry = (0,)*b
    j = 0
    while j < b:
        d = 3 if (b-j) % 2 else 2
        options = triples(*source[:3]) if d == 3 else pairs(carry, *source[j:j+2])
        for block in options:
            partial = assigned + block + source[j+d:]
            if all(independent(before[t:] + partial[:t]) and
                   independent(partial[t:] + after[:t-1])
                   for t in range(j+1,j+d+1)):
                assigned += block[:-1]
                carry = block[-1]
                j += d
                break
        else:
            raise AssertionError((b, len(cols), j))
    return assigned + [carry] + rest


def check(n, b):
    c = adjacent(n,b)
    assert len(c) == n and windows(c,b)
    if 2*b > n or b == 1 and n%2:
        return 0
    base = adjacent(n//2,b)
    c = base+base
    if n%2:
        c = insert(c,b)
    assert len(c) == n and windows(c,b) and orthogonal(c)
    # Symplectic commutation of the 2b binary generators obtained
    # from these F_4 rows and their omega multiples.
    rows = list(zip(*c, strict=True))
    gens = rows + [scale(2,row) for row in rows]
    for x,y in product(gens,repeat=2):
        assert sum(bool(i and j and i != j) for i,j in zip(x,y,strict=True)) % 2 == 0
    if (n,b) == (7,2):
        print('Seven labs, any five consecutive, generator rows over F_4:')
        print(*('  '+''.join('01ab'[x] for x in row) for row in rows), sep='\n')
    return 1


def odd_steps(p):
    """All possible right-hand quotients of a one-direction step."""
    r = next(i for i in range(2,p) if all(x*x % p != i for x in range(p)))
    elts = list(product(range(p),repeat=2))
    one,zero = (1,0),(0,0)

    def plus(a,b):
        return ((a[0]+b[0]) % p, (a[1]+b[1]) % p)

    def times(a,b):
        return ((a[0]*b[0]+r*a[1]*b[1]) % p, (a[0]*b[1]+a[1]*b[0]) % p)

    def bar(a):
        return a[0], -a[1] % p

    def norm(a):
        return times(a,bar(a))

    units = [x for x in elts if norm(x) == one]
    assert len(units) == p+1
    # Unit column (a,b) with norms 2, -1 and partner (-bar b,bar a).
    a = next(x for x in elts if norm(x) == (2,0))
    b = next(x for x in elts if norm(x) == (p-1,0))
    c,d = times((p-1,0),bar(b)),bar(a)
    for t in units:
        s,u = times(b,t),times(d,t)
        assert zero not in (a,s,c,u)
        assert plus(norm(a),norm(s)) == plus(norm(c),norm(u)) == one
        assert plus(times(a,bar(c)),times(s,bar(u))) == zero
    # Scale the nonzero x image to 1; the carry image is arbitrary.
    for carry in elts:
        assert sum(plus(times(c,carry), times(d,t)) == zero for t in units) <= 1


def extend(d):
    for i,j,k in product(range(d), repeat=3):
        u,v,w = (i+j) % d,(i+k) % d,(i+j+k) % d
        assert ((u+v-w) % d,(w-v) % d,(w-u) % d) == (i,j,k)
        assert tuple((t+1) % d for t in (u,v,w)) == (
            (i+1+j) % d,(i+1+k) % d,(i+1+j+k) % d)
        for f in range(d):
            assert (f*u+f*v-f*w) % d == (f*i) % d


if __name__ == '__main__':
    for p in (3,5,7,11):
        odd_steps(p)
    for d in range(2,17):
        extend(d)
    print('Checked four odd primes and the lengthening permutation in dimensions 2 to 16.')
    small_cases()
    ncases = sum(check(n,b) for n in range(1,33) for b in range(1,n+1))
    print(f'Checked binary matrices through n=32 and {ncases} self-orthogonal arrays.')
