"""OpenAI Codex. A cut family separating pairings from their mixtures."""
from math import factorial
from itertools import combinations


def matchings(items):
    if not items:
        yield (0,)
        return
    x, *tail = items
    for i, y in enumerate(tail):
        for rest in matchings(tail[:i]+tail[i+1:]):
            yield tuple(z | (1 << a) for a in (x, y) for z in rest)


def certificate(m):
    n = 2*m
    masks = [1+sum(1 << j for j in c) for c in combinations(range(1, n), m-1)]
    covers = dict.fromkeys(masks, 0)
    size = 0
    for size, choices in enumerate(matchings(list(range(n))), 1):
        for c in choices:
            if c & 1:
                covers[c] |= 1 << (size-1)
    assert all(bits.bit_count() == factorial(m) for bits in covers.values())
    left = (1 << size)-1
    chosen = []
    while left:
        cut = max(covers, key=lambda c: (covers[c] & left).bit_count())
        assert left & covers[cut]
        chosen.append(cut)
        left &= ~covers[cut]
    # Remove redundant cuts and check the final cover.
    for c in chosen.copy():
        total = 0
        for d in chosen:
            if d != c:
                total |= covers[d]
        if total.bit_count() == size:
            chosen.remove(c)
    total = 0
    for c in chosen:
        total |= covers[c]
    assert total.bit_count() == size
    assert m*m < (m-2)*(2*m-1)
    print(m, size, len(chosen), chosen)


if __name__ == '__main__':
    certificate(6)
