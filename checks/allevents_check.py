"""Checks for ALL-EVENTS.md on the product of time and the round sphere S^2.

Its order isomorphisms come from the matrices of SO(2, 3), acting on (cos t, sin t, x). The velocity fields are linear.
"""
import numpy as np

RNG = np.random.default_rng(1)
ETA = np.diag([-1, -1, 1, 1, 1.0])
J = np.zeros((5, 5)); J[1, 0], J[0, 1] = 1, -1    # translation of time
H = 1e-4


def generator():
    a = RNG.normal(size=(5, 5))
    return ETA @ (a - a.T)


def field(m, t, x):
    """time component a and spatial component b"""
    q = m @ np.array([np.cos(t), np.sin(t), *x])
    return q[:2] @ (-np.sin(t), np.cos(t)), q[2:] - q[:2] @ (np.cos(t), np.sin(t)) * x


def rate(m):
    """the field of rate(m) is the time derivative of the field of m"""
    return m @ J - J @ m


def exp(a):
    a = a / 2 ** 12; x = term = np.eye(5)
    for k in range(1, 12):
        term = term @ a / k; x = x + term
    for _ in range(12):
        x = x @ x
    return x


def unit(v):
    return v / np.linalg.norm(v)


def point():
    x = unit(RNG.normal(size=3))
    return RNG.uniform(0, 6), x, unit(np.cross(x, RNG.normal(size=3)))


def mean(m, x):
    return np.mean([field(m, t, x)[0] for t in np.arange(16) * np.pi / 8])


for _ in range(100):
    m = generator(); t, x, v = point(); r = RNG.uniform(0, 3)
    a, b = field(m, t, x); at, bt = field(rate(m), t, x); att, btt = field(rate(rate(m)), t, x)
    # the time derivative, and equations (1) and (2)
    assert abs((field(m, t + H, x)[0] - field(m, t - H, x)[0]) / (2 * H) - at) < 1e-6
    a1, b1 = field(m, t + r, np.cos(r) * x + np.sin(r) * v)
    assert abs(a1 - b1 @ (np.cos(r) * v - np.sin(r) * x) - (a - b @ v)) < 1e-12
    slope = (field(m, t, np.cos(H) * x + np.sin(H) * v)[0] - field(m, t, np.cos(H) * x - np.sin(H) * v)[0]) / (2 * H)
    assert abs(slope - bt @ v) < 1e-6
    # the bracket of the field and its time derivative
    bracket = rate(m) @ m - m @ rate(m)
    assert abs(field(bracket, t, x)[0] - (a * att + b @ btt - at ** 2 - bt @ bt)) < 1e-11

# conjugates of the translation of time have the mean at least one, equal at every place
least = np.inf
for _ in range(300):
    g = exp(RNG.normal() * 0.4 * generator()); k = np.linalg.solve(g, J @ g)
    m = mean(k, point()[1])
    assert abs(m - mean(k, point()[1])) < 1e-8 * abs(m)
    # the pulled back translation is timelike and keeps its direction of time
    t, x, _v = point(); a, b = field(k, t, x)
    assert a * m > 0 and abs(a) > np.linalg.norm(b)
    least = min(least, abs(m))
assert 1 - 1e-9 < least < 1.01
print(f'ok: equations (1), (2) and the bracket on S^2, least mean {least:.6f}')
