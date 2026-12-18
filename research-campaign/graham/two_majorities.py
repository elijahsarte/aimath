"""OpenAI Codex. Verify price bounds and enumerate augmented gateway tests."""
from itertools import combinations, combinations_with_replacement, product

def branch():
    cases=0
    for m in range(2,5):
        for state in combinations_with_replacement([(0,0),(0,1),(0,2),(0,3),
                                                    (1,0),(1,1),(1,2),(3,0)],m):
            emitted=sum((s+t)//2 for s,t in state)
            if emitted>1:
                continue
            R=sum((s+1)//2+t for s,t in state)
            a=sum(s==0 for s,t in state)
            z=state.count((0,0))
            for frozen in range(2-emitted):
                if not (frozen or emitted):
                    assert R+z==m
                for q in range(2,5):
                    if R+q+frozen<m+3:
                        continue
                    for offers in combinations_with_replacement(list(combinations(range(m),2)),q):
                        limit=10 if a==0 else 12 if frozen+emitted or not z else 13 if a==1 else 16
                        for p in product(*offers):
                            prices=[4]*frozen
                            for i,(s,t) in enumerate(state):
                                units=[1]*s+[2]*t+[4]*p.count(i)
                                prices.extend(x+y for x,y in zip(units[::2],units[1::2]))
                            assert len(prices)>=2
                            if sum(sorted(prices)[:2])<=limit:
                                break
                        else:
                            raise AssertionError((state,frozen,offers,limit))
                        cases+=1
    return cases

def budgets():
    rows=0
    for H in range(10):
        for E in range(H+2,18):
            for d,e in product(range(2*(E-H-2)+1),repeat=2):
                if d+e>2*(E-H-2):
                    continue
                for a,b in product(range(5),repeat=2):
                    h=5+E+a+b
                    prices=[]
                    for k,x,forced in [(a,d,True),(b,e,e<2)]:
                        if not k:
                            prices.append(10)
                        elif forced:
                            prices.append(12 if x<4 else 13 if k==1 else 16)
                    assert min(prices)<=h+2+int(H==0)
                    rows+=1
    return rows

if __name__=='__main__':
    assert __debug__
    print(branch(),budgets())
