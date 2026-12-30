"""Finite arithmetic and numerical checks of the arguments in MAJORITY.md."""
from collections import Counter
from itertools import product
from math import comb, pi, sqrt

import numpy as np


def votes(group_for_lab):
    """Keep the residual branch labels so coherence is checked explicitly."""
    groups = max(group_for_lab)+1
    m = 2*(groups//2)
    count = 2**m
    output = Counter()
    for signs in product((-1, 1), repeat=m):
        bits = []
        environment = []
        for missed in group_for_lab:
            visible = [x for i, x in enumerate(signs) if i != missed]
            total = sum(visible)
            bit = (1 if total > 0 else -1) if total else visible[0]
            bits.append(bit)
            environment.extend(bit*x for x in visible)
            assert visible == [bit*x for x in environment[-len(visible):]]
        assert (len(set(bits)) == 1) == bool(sum(signs))
        output[tuple(environment), tuple(bits)] += 1
    assert len(output) == count
    n = len(group_for_lab)
    residuals = {r for r, _ in output}
    overlap_twice = bias = 0
    for r in residuals:
        p, q = output[r, (-1,)*n], output[r, (1,)*n]
        assert p == q
        overlap_twice += (p+q)**2
        bias += 2*p*q
    assert overlap_twice == 2*bias == 2*(count-comb(m, m//2))
    return count


def parity(n):
    """Sum the signs in the averaged product observable of equation (3)."""
    signs = np.array(list(product((-1, 1), repeat=n)))
    inputs = np.array(list(product(range(4), repeat=n)))
    inputs = inputs[inputs.sum(axis=1) % 2 == 0]
    power = (inputs @ signs.T-inputs.sum(axis=1)[:, None]) % 4
    phase = np.array([1, 1j, -1, -1j])
    actual = phase[power].sum(axis=0)
    assert np.array_equal(actual, len(inputs)*(abs(signs.sum(axis=1)) == n))
    return len(inputs)


def profile(b, t, y):
    """Values from Gaussian integration, without any differential equation."""
    normal = np.linspace(-10, 10, 6001)
    weights = np.exp(-normal**2/2)/sqrt(2*pi)*(20/6000)
    z = (1+np.tanh(2*b*(y-sqrt(t)*normal/2)))/2
    density = 4*b*z*(1-z)
    slope = 4*b*(1-2*z)
    return np.array([weights @ h for h in (z, density, density*slope,
                                              density*(slope*slope-8*b*density))])


def quantile_density(b, t, v):
    lo, hi = -100, 100
    for _ in range(54):
        mid = (lo+hi)/2
        p, d, *_ = profile(b, t, mid)
        if p < v:
            lo = mid
        else:
            hi = mid
    return d


def test_profile():
    # Check J_t = J^2 J_vv / 8 by time differences at fixed quantiles.
    step = 1e-5
    for b, t, y in product((.2, .9, 2.), (.2, .85), (-.7, 0., .48)):
        v, j, d, dd = profile(b, t, y)
        jt = (quantile_density(b, t+step, v) - quantile_density(b, t-step, v))/(2*step)
        assert abs(8*jt-(dd-d*d/j)) < 2e-7
    previous = 0
    for b in (.01, .1, .5, 1, 2, 8, 40):
        k = profile(b, 1, 0)[1]
        assert previous < k < min(b, sqrt(2/pi))
        previous = k
    assert sqrt(2/pi)-previous < .001


def conjunction(n, d):
    """Check the relative-error Chebyshev majorant at every Hamming weight."""
    j = (d-2)//2
    k = np.arange(n+1)
    coeff = np.zeros(j+1)
    coeff[j] = 1
    value = np.polynomial.chebyshev.chebval(1+2*(1-k)/(n-1), coeff)
    eta = 1/value[0]**2
    factor = (n-k)*(n-k-1)/(n*(n-1))
    h = factor*(value/value[0])**2
    assert h[0] == 1 and np.all(h >= 0)
    assert np.all(h[1:] <= eta*factor[1:]*(1+1e-10))
    if n <= 200:
        rng = np.random.default_rng(53)
        for angles in (rng.uniform(0, pi/2, n), np.full(n, .01), np.full(n, pi/2-.01)):
            for u, v in [(np.cos(angles), np.sin(angles)),
                         (np.sin(angles), np.cos(angles))]:
                law = np.ones(1)
                for a in u:
                    law = np.convolve(law, [a, 1-a])
                error = h @ law-u.prod()
                assert -1e-12 <= error <= eta*(1-u.prod()-v.prod()+2**(-n/2))+1e-12
    return n+1


def prior_marginals(n):
    """Test the full-product correction for a dephased four-symbol GHZ."""
    # Label amplitudes sqrt(1:2:3:4). Use the two diagonal product means
    # and the coherent off-diagonal correction; never build a 4**n matrix.
    rng = np.random.default_rng(n)
    amplitudes = np.sqrt(np.arange(1, 5)/10)
    for _ in range(8):
        joint = np.ones((4, 4), complex)
        for _ in range(n):
            q, _ = np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))
            joint *= (q*rng.random(4)) @ q.conj().T
        correction = amplitudes @ joint @ amplitudes-np.diag(joint) @ (amplitudes**2)
        assert abs(correction) <= 2**(1-n)+1e-13


def weighted_claim():
    rng = np.random.default_rng(694)
    for n in (3, 5, 13, 49):
        for _ in range(80):
            missed = list(rng.integers(1, 2**n, 10))
            missed += [(1 << n)-1-(1 << i) for i in range(n)]
            weights = rng.dirichlet(np.ones(n))
            total = lambda a, h: sum(x for j, x in enumerate(a) if h & (1 << j))
            gamma = min(total(weights, h) for h in missed)
            eta = .9*gamma
            lower = np.minimum(weights, eta)
            w = lower+(1-sum(lower))/n
            assert max(w) <= eta+1/n+1e-12
            assert all(total(w, h) >= eta-1e-12 for h in missed)


if __name__ == "__main__":
    branches = sum(votes(list(range(n))) for n in range(3, 13))
    branches += sum(votes([i % g for i in range(12)]) for g in range(3, 10))
    settings = sum(parity(n) for n in range(3, 7))
    test_profile()
    points = sum(conjunction(n, d) for n, d in ((12, 9), (100, 26), (200, 60),
                                                (1000, 202), (5000, 1002)))
    for n in range(2, 17):
        prior_marginals(n)
    weighted_claim()
    print(f"{branches} coherent branches, {settings} parity settings, "
          f"{points} Chebyshev values and numerical profile checks passed")
