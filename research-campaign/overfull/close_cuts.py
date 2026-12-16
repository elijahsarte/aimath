"""OpenAI Codex. Endpoint arithmetic for close cuts and their exceptional set."""
from itertools import combinations, product


def verify(k, j):
    assert 2 <= j and 6*j+5 <= k
    # Individual corner, three large corners, two small corners, small shore.
    assert 4*(k-3) > 3*k + 2*j - 2
    assert 6*(k-2) > 5*k + 2*j - 4
    assert all(s*(k-s-1) > 2*k+2*j-2 for s in range(3, 7))
    assert all(s*(k-s-1) > k+2*j-1 for s in range(2, 10))
    for deficits in product(range(4), repeat=3):
        if sum(deficits) >= 6:
            assert sum(d*(k+1-d) for d in deficits) > 5*k+2*j-4


def balls():
    # Binary diameter two families through zero, on four coordinates.
    masks = [x for x in range(1, 16) if x.bit_count() <= 2]
    count = 0
    for size in range(1, len(masks)+1):
        for tail in combinations(masks, size):
            if any((x ^ y).bit_count() > 2 for x, y in combinations(tail, 2)):
                continue
            count += 1
            if len(tail) >= 4:
                assert any(all((x ^ center).bit_count() <= 1 for x in (0,)+tail)
                           for center in (0, 1, 2, 4, 8))
    return count


if __name__ == '__main__':
    count = 0
    for k in range(17, 501):
        for j in range(2, (k-5)//6+1):
            verify(k, j)
            count += 1
    print(count, balls())
