"""Classical encoders for OMITTED-PAIRS.md. Tests use integer masses."""
from collections import Counter
from itertools import combinations, product
from math import prod


def check(laws, omitted, size=None, supports_only=False):
    assert len(set().union(*laws)) == sum(map(len, laws))
    if size is not None:
        assert all(len(p) == size for p in laws)
    for mask in omitted:
        views = []
        for p in laws:
            totals = Counter()
            for word, weight in p.items():
                totals[word & ~mask] += weight
            views.append(set(totals) if supports_only else totals)
        assert all(row == views[0] for row in views)


def graph(n, edges):
    vertices = range(n)
    words = range(1 << n)
    omitted = [(1 << i) | (1 << j) for i, j in edges]
    cover = min((c for c in words if all(c & e for e in omitted)), key=int.bit_count)
    active = sum(1 << i for i in vertices if any(i in edge for edge in edges))
    laws = [{}, {}]
    for w in words:
        if w & ~cover == 0:
            laws[w.bit_count() % 2][w] = 1
    check(laws, omitted, 1 << (cover.bit_count() - 1))
    three = [{}, {}, {}]
    for w in words:
        three[w.bit_count() % 3][w] = 1
    check(three, omitted, supports_only=True)
    colors = next((c for c in product((1, 2, 3), repeat=n)
                   if all(c[i] != c[j] for i, j in edges)), None)
    if colors:
        four = [{} for _ in range(4)]
        for w in words:
            if w & ~active:
                continue
            label = 0
            for i in vertices:
                if w & (1 << i):
                    label ^= colors[i]
            four[label][w] = 1
        check(four, omitted, 1 << (active.bit_count() - 2))
    return cover.bit_count(), bool(colors)


def support_examples(n):
    omitted = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    for multiple in (4, 5, 8):
        pair = [{}, {}]
        for w, signs in enumerate(product((-1, 1), repeat=n)):
            factor = {4: 1 + signs[0], 5: sum(signs[:3]) - 1, 8: 1}[multiple]
            weight = prod(signs) * factor
            if weight:
                pair[int(weight < 0)][w] = abs(weight)
        check(pair, omitted, multiple << (n - 4))
        assert (len(set(pair[0].values())) == 1) == (multiple != 5)


if __name__ == '__main__':
    count = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for length in range(1, len(pairs) + 1):
            for edges in combinations(pairs, length):
                graph(n, edges)
                count += 1
    assert graph(7, list(combinations(range(7), 2))) == (6, False)
    assert graph(7, [(i, (i + 1) % 7) for i in range(7)]) == (4, True)
    for n in range(4, 10):
        support_examples(n)
    print(f'{count} graphs through five vertices, both seven-lab layouts, support examples through n=9.')
