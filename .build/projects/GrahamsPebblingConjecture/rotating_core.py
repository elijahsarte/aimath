"""OpenAI Codex. Verify the weighted incidence charge under core rotation."""
from itertools import product


def check(b):
    checked = 0
    for stock in product(range(3), repeat=b):
        if any(stock[i] and stock[(i+1) % b] and
               max(stock[i], stock[(i+1) % b]) == 2 for i in range(b)):
            continue
        keep = next((i for i in range(b) if stock[i]), 0)
        rest = list(stock)
        rest[keep] = 0
        degrees = [rest[i]+rest[i-1] for i in range(b)]
        assert max(degrees) <= 2
        assert degrees[keep] <= 1 and degrees[(keep+1) % b] <= 1
        paid = sum(q > 0 for i,q in enumerate(degrees) if i not in (keep, (keep+1) % b))
        low = sum(s == 0 for i,s in enumerate(stock) if i != keep)
        assert low+paid-rest.count(2) >= b-2
        if not any(s == 2 for s in stock) and all(
                not (stock[i] and stock[i-1]) for i in range(b)):
            assert rest.count(1) <= (b-2)//2 or not any(stock)
        checked += 1
    return checked


if __name__ == "__main__":
    print(sum(check(b) for b in range(4, 11)))
