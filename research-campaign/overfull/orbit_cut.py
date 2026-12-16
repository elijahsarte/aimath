"""OpenAI Codex. Worst interior cut demand over reachable mobile positions."""
from itertools import product, combinations


def demand(x, y, split, frozen=0):
    """x,y list ordinary cut parity bits. frozen counts odd frozen demands."""
    assert 0 <= split <= len(x)
    return frozen + sum(x) + sum(y) + split - 2*max(0, split-x.count(0))


def replay():
    count = strict = 0
    for n in range(2, 9):
        for x in product(range(2), repeat=n):
            for y in product(range(2), repeat=2):
                for s in range(n):
                    vals = [sum((a+int(i in flip)) % 2 for i, a in enumerate(x))
                            + sum(y) for flip in combinations(range(n), s)]
                    assert max(vals) == demand(x, y, s)
                    count += 1
                    strict += min(vals) < max(vals)
    return count, strict


if __name__ == '__main__':
    print(replay())
