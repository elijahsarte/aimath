"""OpenAI Codex. Exact arithmetic for paired fibers of a short interface."""
from itertools import product


def check():
    exceptional = set()
    cases = 0
    for n, b, k in product(range(20, 101), range(9, 41), range(2, 8)):
        cap = (max(n-1+4*k, 7+8*k)-n)//2
        if k <= 3:
            assert cap <= b-3
            continue
        initial = 2*b-3-(b//2 if k < 6 else 0)
        for excess in range(initial+1, cap+1):
            mass = n+2*excess
            assert mass > n-1+4*k
            assert 2*mass-(7+8*k) >= 40
            assert excess <= 4*(b-2)
            exceptional.add((n, b, k))
            cases += 1
    print(cases, len(exceptional))


if __name__ == "__main__":
    check()
