"""Six copies for three helper qubits. See notes/LINKING.md."""
from itertools import combinations, product

from linking_check import rank, space


def multiply(a, b):
    """Binary field with modulus t^6 + t + 1."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a >= 64:
            a ^= 67
        b >>= 1
    return c


def split_three():
    columns = ((33, 18, 12, 4, 2, 1),
               (8, 34, 20, 9, 4, 2),
               (21, 44, 59, 22, 13, 6))
    labels = []
    for matrix in columns:
        assert all((x >> j & 1) == (y >> i & 1)
                   for i, x in enumerate(matrix) for j, y in enumerate(matrix))
        labels.append([(x, y) for x, y in enumerate(space(matrix)) if x])
    for size in range(1, 4):
        for sites in combinations(labels, size):
            for words in product(*sites):
                assert rank(row for word in words for row in word) > size


def split_two():
    single = [(x, multiply(58, x)) for x in range(1, 64)]
    assert all(rank(word) == 2 for word in single)
    # Normalize the two input coordinates up to common field scaling.
    double = [(0, 1, 8, 6)]
    for t in range(64):
        double.append((1, t, 2 ^ multiply(8, t), 8 ^ multiply(6, t)))
    for word in double:
        assert rank(word) >= 3
        assert all(rank(word + pair) >= 4 for pair in single)


def scalar_obstruction():
    inverse = {x: next(y for y in range(1, 64) if multiply(x, y) == 1)
               for x in range(1, 64)}
    orbits = {frozenset((x, x ^ 1, inverse[x], inverse[x] ^ 1,
                         inverse[x ^ 1], inverse[x ^ 1] ^ 1))
              for x in range(2, 64)}
    assert len(orbits) == 11 and sum(map(len, orbits)) == 62
    for a, b, c in combinations(orbits, 3):
        assert any((x ^ y) in c or multiply(x, y) in c for x, y in product(a, b))


if __name__ == '__main__':
    split_three()
    split_two()
    scalar_obstruction()
    print('Six-copy bases for 1+1+1 and 1+2 verified. All 165 scalar triples fail.')
