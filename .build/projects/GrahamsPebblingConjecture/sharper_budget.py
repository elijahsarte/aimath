"""OpenAI Codex. Exact finite replay for the sharpened cyclic budget."""
from itertools import product


def verify():
    cases = 0
    balanced = []
    for n, b in product(range(8, 97), range(9, 49)):
        if n + 2*b < 36 or n + 4*b < 68:
            continue
        for k in range(2, 8):
            excess = (max(n-1+4*k, 7+8*k)-n)//2
            for active in range(b):
                if (k >= 6 and active) or (k >= 4 and 2*active > b):
                    continue
                for heavy in range(1 if k >= 4 else active+1):
                    paid = max(0, active+heavy-2, b-2 if k >= 4 else 0)
                    assert excess + heavy <= b-1-active+paid
                    cases += 1
        if n == 2*b+2:
            balanced.append(b)
    assert min(balanced) == 11
    print(cases, min(balanced))


if __name__ == "__main__":
    verify()
