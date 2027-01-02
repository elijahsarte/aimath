"""Compare token matching with legal moves on directed two-layer graphs."""

from functools import cache
from itertools import combinations_with_replacement, product


@cache
def matching(tokens):
    if not tokens:
        return 0
    first, *rest = tokens
    best = matching(tuple(rest))
    for i, mask in enumerate(rest):
        if first & mask:
            best = max(best, 1 + matching(tuple(rest[:i] + rest[i+1:])))
    return best


def move_search(h, masks):
    # Omit the absorbing root from the state. Each move decreases total stock.
    exits = [(None,)] * h + [
        tuple(i for i in range(h) if m >> i & 1) for m in masks
    ]

    @cache
    def score(board):
        best = 0
        for i, pile in enumerate(board):
            if pile < 2:
                continue
            for dest in exits[i]:
                nxt = list(board)
                nxt[i] -= 2
                if dest is not None:
                    nxt[dest] += 1
                best = max(best, (dest is None) + score(tuple(nxt)))
        return best

    return score


def check():
    cases = certified = tight = 0
    for h in range(2, 5):
        for masks in combinations_with_replacement(range(1, 1 << h), 2):
            score = move_search(h, masks)
            d = min(m.bit_count() for m in masks)
            for mid in product(range(3), repeat=h):
                odds = tuple(1 << i for i, x in enumerate(mid) if x % 2)
                bank = sum(x // 2 for x in mid)
                for x, y in product(range(6), repeat=2):
                    far = (masks[0],) * (x // 2) + (masks[1],) * (y // 2)
                    actual = score(mid + (x, y)) - bank
                    assert actual == matching(far + odds), (mid, masks, x, y)
                    cases += 1
                    if d < 2:
                        continue
                    # Test the first unattainable target and the last attainable.
                    mass = len(odds) + 2 * len(far)

                    def threshold(k):
                        return h + max(2*k, 4*k + 2 - d)

                    assert mass <= threshold(actual)
                    tight += mass == threshold(actual)
                    certified += actual > 0 and mass > threshold(actual - 1)
    print(f"{cases} boards, {certified} positive optima certified, "
          f"{tight} equalities at first failure")


if __name__ == "__main__":
    check()
