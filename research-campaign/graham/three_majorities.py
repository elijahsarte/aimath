"""OpenAI Codex. Verify the three-exit price cases after folding."""
from itertools import combinations_with_replacement

def verify():
    cases=0
    for h in range(6,30):
        for a,b,c in combinations_with_replacement(range(9),3):
            for E in range(2,h):
                if h < 5+E+a+b+c:
                    continue
                for H in range(E-1):
                    if h < 4+H+E+a+b+c:
                        continue
                    # At most one can fail the doubled deficit test.
                    for miss in (-1,0,1,2):
                        if miss>=0 and E==H+2:
                            continue
                        prices=[]
                        for i,k in enumerate((a,b,c)):
                            if not k:
                                prices.append(10-int(H==0))
                            elif i!=miss:
                                prices.append((13 if k==1 else 16)-int(H==0))
                        assert min(prices)<=h+2,(h,E,H,a,b,c,miss,prices)
                        cases+=1
    return cases

if __name__=='__main__':
    assert __debug__
    print(verify())
