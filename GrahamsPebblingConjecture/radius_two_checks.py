"""Constructive rooted certificates on products of two and three stars."""

from functools import cache

from pooled_star_checks import boards, scores


def parity(board, m, n):
    # Row-major grid, root at (0,0). Keep one pair in reserve.
    width = n + 1
    middle = list(board[1:width]) + list(board[width::width])
    exits = None
    for i in range(1, m+1):
        for j in range(1, n+1):
            pairs = board[i*width+j] // 2
            if pairs and exits is None:
                exits = j-1, n+i-1
                pairs -= 1
            middle[j-1] += pairs
    direct = board[0] + sum(x // 2 for x in middle)
    if exits is None:
        return direct, direct
    a, b = exits
    return direct + max(middle[a] % 2, middle[b] % 2), direct + middle[a] % 2


@cache
def output(board, m, n):
    # scores expects the target last in each star.
    rows = [board[i+1:i+n+1] + (board[i],)
            for i in range(0, len(board), n+1)]
    return max(parity(board, m, n)[0], *scores(rows, (), n)[:2])


def check_local(m, n, limit):
    size = (m+1)*(n+1)
    count = forced = 0
    for total in range(limit+1):
        for board in boards(size, total):
            charge = sum((x+1)//2 for x in board)
            chosen, fixed = parity(board, m, n)
            assert charge <= size + 4*(chosen//2), board
            forced += charge > size + 4*(fixed//2)
            assert total < size + 4*output(board, m, n), board
            count += 1
    return count, forced


def check_product(m, n, d, q):
    size = (m+1)*(n+1)
    count = 0
    for board in boards(size*(d+1), size*(d+1) + 8*(q-1)):
        home, *ds = [board[i:i+size] for i in range(0, len(board), size)]
        pooled = sum(output(b, m, n)//2 for b in ds)
        gathered = tuple(x + sum(y//2 for y in ys)
                         for x, *ys in zip(home, *ds))
        assert max(pooled, output(gathered, m, n)) >= q, board
        count += 1
    return count


if __name__ == "__main__":
    cases = [(1, 1, 16), (1, 2, 12), (2, 2, 10)]
    counts, forced = zip(*(check_local(*case) for case in cases))
    assert sum(forced) > 0
    print(sum(counts), "local boards,", sum(forced), "requiring a switch for parity")
    products = [(1, 1, 1, 2), (1, 2, 1, 1), (1, 1, 2, 1)]
    print(sum(check_product(*case) for case in products), "three-star boards")
