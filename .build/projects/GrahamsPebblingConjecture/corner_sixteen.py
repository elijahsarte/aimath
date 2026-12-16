"""OpenAI Codex. Exact cyclic credit and mass budgets at order sixteen."""
from itertools import product


def pairing_budget(credits, k):
    first = max(range(7), key=credits.__getitem__)
    deleted = tuple(credits[(first+i) % 7] for i in range(1, 7))
    unmatched = deleted.index(0) if 0 in deleted else 0
    # The omitted incidence graph is a path. Pair toward the unmatched far site.
    pairs = [(i, i if i < unmatched else i-1)
             for i in range(6) if i != unmatched]
    assert sorted(a for _, a in pairs) == list(range(5))
    cap = (15, 19, 23)
    total = int(deleted[unmatched] == 0)
    for i, _ in pairs:
        b = deleted[i]
        near = 15 if k >= 4 or b > 0 else 19
        total += 32 - (near + cap[b] + 32 - 6)//2
    return total


def check():
    checks = 0
    savings = {3: 7, 4: 16, 5: 16, 6: 21, 7: 21}
    for k, minimum in savings.items():
        for c in product(range(4 - k//2), repeat=7):
            if any(a*b and (k >= 4 or max(a,b) >= 2)
                   for a,b in zip(c, c[1:] + c[:1])):
                continue
            assert pairing_budget(c, k) >= minimum
            checks += 1
    residual = []
    for k in range(2, 8):
        cap = max(15 + 4*k, 7 + 8*k)
        for e in range(1, (cap-16)//2 + 1):
            for mass in range(16+2*e, cap+1):
                if e <= (5 if k <= 3 else 9 if k <= 5 else 11):
                    continue
                fuel = max(0, 2*mass-7-8*k) if mass > 15+4*k else 0
                if fuel >= 8 and e <= savings[k]:
                    continue
                if k >= 6 and fuel >= 48 and e <= 26:
                    continue
                residual.append((k,e,mass))
    assert residual == [(7,12,40), (7,12,41), (7,12,42), (7,12,43),
                        (7,13,42), (7,13,43)]
    print(checks, "cyclic credit profiles", residual)


if __name__ == "__main__":
    check()
