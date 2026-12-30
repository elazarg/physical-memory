"""Exact certificate for the continuous four-party bound in BINARY-SUMS.md.

All numbers are in Q(sqrt(2),sqrt(5)). Interval evaluation is used only
for the sign of a reduced polynomial at the positive primitive element.
No sampling of angles, states or strategies is involved.
"""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import isqrt, prod
from pathlib import Path
import sys
import re

from sympy import QQ, sqrt


if not __debug__:
    raise RuntimeError("Run the exact certificate without Python optimization")


K = QQ.algebraic_field(sqrt(2) + sqrt(5))
h = K.unit
root2 = (h**3 - 11*h)/6
root5 = h - root2
assert root2**2 == K(2) and root5**2 == K(5)
scale = 10**20
lo = QQ(sum(isqrt(n*scale**2) for n in (2, 5)), scale)
hi = lo + QQ(2, scale)


def nonnegative(number):
    """A certified lower bound. A zero coefficient reduces to zero exactly."""
    return sum(c*(lo if c > 0 else hi)**j
               for j, c in enumerate(reversed(number.to_list()))) >= 0


u = root2/2
alpha = 1+u
x = (root2*root5-1)/3
beta = x*(2-x*x)/2
a = (K(7)/8+2*beta)/(K(1)/2+4*beta*(1-u))
lam = root2-1
w = lam/2
R = (1+w*w)/(4*w*w)
tau = 4*(1-u)*(a-alpha)/(1-x)
assert a == alpha*(1+tau*(1-x)/2)
assert x*(3*x+2) == K(3)
assert ((2-x*x)**2-1)/8 == beta*(1-x)
assert all(nonnegative(z) for z in (
    tau, 1-tau, x, 1-x, R-alpha, a-tau*(3-x)*R/2-(1-tau), 4*w/(1+w*w)-x))


def row(v, z, first):
    """A coefficient row after restoring its denominator."""
    denom = 1+v*z
    c = (1-v*z)/denom
    s = (v+z)/denom
    r = R*(1-c) if first else K(1)/2
    d = (a*(1-c)-tau*(3-x)*r/2)/(1-tau)
    return (denom*(1+(v != z)), r,
            (c, s), (1-d, d), (1-r, r), (1-(2-x)*r, x*r))


rows = [row(K.zero, K.zero, True), row(K.zero, w, True),
        row(w, w, True), row(w, lam, False), row(lam, lam, False)]
assert rows[2] == row(w, w, False)


def diagonal(entries, radii):
    # Average of prod(E +/- r*sqrt(1-x^2)). Keep even and odd parts.
    even, odd = K.one, K.zero
    for e, r in zip(entries, radii):
        even, odd = even*e + (1-x*x)*odd*r, even*r + odd*e
    return even


@cache
def coefficient(signed_digits):
    selected = [rows[d] for d, _ in signed_digits]
    weights, radii, *pairs = zip(*selected)
    choices = [j for _, j in signed_digits]
    values = [[tuple(v[j ^ f] for v, j in zip(pair, choices)) for f in (0, 1)]
              for pair in pairs]
    C, D, _, J = (prod(v)+prod(vp) for v, vp in values)
    diag = sum(diagonal(e, radii) for e in values[2])
    return prod(weights)*(a-1-a*C+(1-tau)*D+tau*(diag+J)/2)


def certificate():
    note = (Path(__file__).resolve().parents[1]/"notes"/"BINARY-SUMS.md").read_text()
    pairs = re.findall(r"^\| (\d{4}) \| \$(-\d+)\$ \| (\d{4}) \| \$(\d+)\$ \|$", note, re.M)
    assert len(pairs) == 7
    lower = {tuple(map(int, digits)): int(b)
             for r, u0, s, v0 in pairs for digits, b in ((r, u0), (s, v0))}
    assert len(lower) == 14
    return lower


def check_coefficients(lower):
    entries = 0
    for digits in combinations_with_replacement(range(5), 4):
        bound = K(lower.get(digits, 0))/1000
        minimum = None
        for choices in product(range(2), repeat=4):
            c = coefficient(tuple(sorted(zip(digits, choices))))
            assert nonnegative(c-bound), (digits, choices, c, bound)
            if minimum is None or nonnegative(minimum-c):
                minimum = c
            entries += 1
        if "--table" in sys.argv:
            print("".join(map(str, digits)), "exact minimum", K.to_sympy(minimum))
    return entries


def check_payments(lower):
    # A replacement preserves the interval at each site. Step +/-1 from
    # digit 1 stays in {0,1,2}, and from 3 it stays in {2,3,4}.
    negative = {p for p in lower if lower[p] < 0}
    for starts in product((0, 2), repeat=4):
        spent = Counter()
        for powers in product(range(3), repeat=4):
            digits = tuple(i+j for i, j in zip(starts, powers))
            key = tuple(sorted(digits))
            if key not in negative:
                continue
            assert key.count(1) >= 3 or key.count(3) >= 2
            active = 1 if key.count(1) >= 3 else 3
            k = key.count(active)
            offsets = {2: (-1, 1), 3: (-1, 0, 1), 4: (-1, -1, 1, 1)}[k]
            payments = []
            for delta in set(permutations(offsets)):
                it = iter(delta)
                p = tuple(j+next(it) if v == active else j for v, j in zip(digits, powers))
                assert all(0 <= r <= 2 for r in p)
                payments.append(p)
            # The geometric mean of the paying monomials is the required one.
            assert all(sum(col) == j*len(payments)
                       for col, j in zip(zip(*payments), powers))
            for p in payments:
                spent[p] += QQ(-lower[key], len(payments))
        for powers, cost in spent.items():
            key = tuple(sorted(i+j for i, j in zip(starts, powers)))
            assert cost <= lower[key], (starts, powers, cost, lower[key])


if __name__ == "__main__":
    bounds = certificate()
    count = check_coefficients(bounds)
    assert count == 1120
    check_payments(bounds)
    print(f"{count} exact coefficient bounds and all 16 four-party interval boxes passed")
