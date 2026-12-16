"""OpenAI Codex. Exact remaining cyclic budgets at order fourteen."""
from collections import Counter
from itertools import product


def pair_floors():
    savings = {}
    for k in range(3, 8):
        budgets = []
        for c in product(range(4-k//2), repeat=6):
            if any(x*y and (k >= 4 or max(x,y) >= 2)
                   for x,y in zip(c,c[1:]+c[:1])):
                continue
            kept = max(range(6), key=c.__getitem__)
            deleted = [c[(kept+i)%6] for i in range(1, 6)]
            unmatched = deleted.index(0) if 0 in deleted else 0
            saving = int(deleted[unmatched] == 0)
            for i, credit in enumerate(deleted):
                if i == unmatched:
                    continue
                near = 13 if k >= 4 or credit else 17
                far = (13, 17, 23)[credit]
                saving += max(0, 28-(near+far+28-5)//2)
            budgets.append(saving)
        savings[k] = min(budgets)
    assert savings == {3: 5, 4: 13, 5: 13, 6: 17, 7: 17}
    return savings


def minimum_credit(pairs, even, corner_limit=None):
    lower = 99
    for er, ez in product(range(2), repeat=2):
        for ea in range(7):
            eb = even-er-ez-ea
            if not 0 <= eb <= 6:
                continue
            for r in range(pairs+1):
                for a in range(pairs-r+1):
                    for z in range(pairs-r-a+1):
                        if corner_limit is not None and 2*z+1-ez > corner_limit:
                            continue
                        b = pairs-r-a-z
                        extra = max(0,z-(6-eb))//2
                        total = b+min(z,6-eb)+extra
                        if total >= 6:
                            gain = (total+6-ea-max(1,eb-extra)+1)//2
                        elif ea <= 1:
                            gain = (total+1)//2
                        else:
                            gain = max(0,total-(ea//2-1))//2
                        lower = min(lower, 1-er+2*r+a+gain)
    return lower


def check():
    savings = pair_floors()
    residual = []
    cleared = Counter()
    for k in range(2, 8):
        upper = max(13+4*k,7+8*k)
        for e in range(1,(upper-14)//2+1):
            for mass in range(14+2*e,upper+1):
                if e <= (4 if k <= 3 else 7 if k <= 5 else 9):
                    continue
                fuel = max(0,2*mass-7-8*k) if mass > 13+4*k else 0
                if fuel >= 8 and e <= savings[k]:
                    continue
                if k >= 6 and (fuel >= 56 or (fuel >= 48 and e <= 21)):
                    continue
                even = mass-14-2*e
                pairs = mass-14-e
                if minimum_credit(pairs,even) > k:
                    cleared[k] += 1
                else:
                    residual.append((k,e,mass))
    assert cleared == {3: 14, 5: 18, 6: 7, 7: 19}
    assert residual == ([(6,10,37)] + [(7,10,m) for m in range(35,42)]
                        + [(7,11,m) for m in range(37,42)]
                        + [(7,12,m) for m in range(39,42)])
    for k,e,mass in residual:
        assert e <= savings[k]
        assert minimum_credit(mass-14-e,mass-14-2*e,corner_limit=7) >= 8
    print(dict(cleared), "ruled out by extra credits;",
          len(residual), "more ruled out using the corner cap")


if __name__ == "__main__":
    check()
