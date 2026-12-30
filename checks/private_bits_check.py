"""Exact rational layouts and linear codes in PRIVATE-BITS.md.

Check the landing inequalities in the original metric, including strict
margins. Compute what each reader learns by row reduction over F_2.
"""
from fractions import Fraction as F
from itertools import combinations, product

if __package__:
    from .disclosure_check import partition, projects
    from .knowledge_check import interval
else:
    from disclosure_check import partition, projects
    from knowledge_check import interval


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def cut(form):
    alpha, w = form
    d = alpha**2 - dot(w,w)
    assert d > 0
    return tuple(2*x / d for x in w), 2*alpha/d


def evaluate(form, u):
    alpha, w = form
    return alpha-dot(w,u)


def direction(x, y):
    s = (x*x+y*y)/4
    return x/(1+s), y/(1+s), (1-s)/(1+s)


def at_site(cuts, u, level, expected):
    assert dot(u,u) == 1 and level > 0
    radius = 1/level
    site = tuple(radius*x for x in u)
    assert dot(site,site) == radius**2
    seen = set()
    for i,(p,t) in enumerate(cuts):
        diff = tuple(x-y for x,y in zip(site,p))
        if t >= radius:
            assert dot(diff,diff) != (t-radius)**2
            if dot(diff,diff) < (t-radius)**2:
                seen.add(i)
    assert seen == expected
    return frozenset(seen)


def layout(a, b):
    delta = F(1, 4*max(a,b)**2)
    xs = [(i+1)*delta for i in range(a)]
    ys = [(j+1)*delta for j in range(b)]
    rows = [(F(3), (x,0,(1-x*x)/2)) for x in xs]
    cols = [(F(2), (0,-y,(y*y-1)/2)) for y in ys]
    cuts = [cut(f) for f in rows+cols]
    for p,t in cuts:
        assert dot(p,p) < t*t
    for (p,t),(q,v) in combinations(cuts,2):
        d = tuple(x-y for x,y in zip(p,q))
        assert dot(d,d) > (t-v)**2
    grid, singles = {}, []
    outer = set(range(a,a+b))
    for i,x in enumerate(xs):
        for j,y in enumerate(ys):
            u = direction(x,y)
            lo,hi = evaluate(rows[i],u),evaluate(cols[j],u)
            assert lo < hi
            assert (x*x+y*y)/2 <= delta/4
            grid[i,j] = at_site(cuts, u, (lo+hi)/2, {i} | (outer-{a+j}))
    for j,y in enumerate(ys):
        # A rational unit direction close to the negative normal (0,y,1).
        u = tuple(-v for v in direction(F(0),y))
        levels = [evaluate(f,u) for f in rows+cols]
        lo,hi = sorted(levels)[:2]
        assert levels[a+j] == lo < hi
        singles.append(at_site(cuts,u,(lo+hi)/2,{a+j}))
    return grid, singles


def code(a, b, grid, singles, limited):
    # A bit mask names a linear form on the n inputs and the private choices.
    n = a+b
    free = n
    registers = []

    def share(i, groups):
        nonlocal free
        last = 1 << i
        for group in groups[:-1]:
            registers.append((group, 1 << free))
            last ^= 1 << free
            free += 1
        registers.append((groups[-1],last))

    for i in range(a):
        share(i, [grid[i,j] for j in range(b)])
    for j in range(b):
        if limited:
            other = [k for k in range(b) if k != j]
            assert a >= 2 and len(other) >= 2
            share(a+j, [grid[h % a,k] for h,k in enumerate(other)])
        else:
            share(a+j, [singles[j]])
    return registers, free-n


def reduce_rows(rows):
    basis = {}
    for row in rows:
        while row:
            high = row.bit_length()-1
            if high not in basis:
                basis[high] = row
                break
            row ^= basis[high]
    return basis


def verify(a, b, limited):
    n = a+b
    grid, singles = layout(a,b)
    records, choices = code(a,b,grid,singles,limited)
    assert len(records) == (b*(n-1) if limited else a*b+b)
    assert choices == (a*(b-1)+b*(b-2) if limited else a*(b-1))
    assert len(reduce_rows(v for _,v in records)) == n+choices
    for i in range(n):
        heard = [v for g,v in records if i in g]
        # Eliminate the random coordinates first. The remaining row space
        # consists of exactly the input parities fixed by the transcript.
        clean = {j:v for j,v in reduce_rows(heard).items() if j < n}
        assert clean == {i:1 << i}
        if n <= 5:
            histories = list(range(1 << (n+choices)))
            inputs = [h % (1 << n) for h in histories]
            view = partition(tuple((r & h).bit_count()%2 for r in heard) for h in histories)
            assert projects(inputs, view, [(h >> i)&1 for h in range(1 << n)])


def boundary():
    source = F(1,2),0
    assert [max(F(0),v) for v in interval(source, (F(1,4),2))] == [0,F(11,8)]
    assert [max(F(0),v) for v in interval(source, (1,2))] == [0,F(7,4)]


if __name__ == '__main__':
    boundary()
    for a,b in product(range(2,8),range(3,9)):
        verify(a,b,False)
        verify(a,b,True)
    print('36 rational layouts. Exact receipts, ranks and disclosure for both codes passed.')
    print('For 4+4 readers, 16 sites use 28 bits, or 20 sites use 20 bits.')
