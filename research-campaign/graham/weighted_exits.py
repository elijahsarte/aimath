"""OpenAI Codex. Four-transfer allocation and rational exit capacities."""
from itertools import combinations, combinations_with_replacement, product

def check():
    count=0
    for m in range(2,7):
        for offers in combinations_with_replacement(list(combinations(range(m),2)),4):
            for p in product(*offers):
                # 0 and 1 vacant, all others have one direct unit.
                if sum((int(i>=2)+p.count(i))//2 for i in set(p))>=2:
                    break
            else:
                raise AssertionError(offers)
            count+=1
    prices=0
    for H in range(21):
        for E in range(H+2,31):
            for a in range(8):
                for d in range(2*E-2*H-3):
                    h=5+E+a
                    limit=10 if not a or d<=1 else 12 if d<=3 else 13 if a==1 else 14 if d<=5 else 16
                    if limit>h+2+int(H==0):
                        assert (a,d)==(2,6) and H<=1 and h>=12
                        assert 2+4*H<H+9
                    prices+=1
    return count,prices

if __name__=='__main__':
    assert __debug__
    print(check())
