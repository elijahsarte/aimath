"""OpenAI Codex. All zero-deficit ordinary tests at price nine."""
from itertools import combinations_with_replacement

def audit():
    checked=survive=0
    for m in range(1,8):
        opts=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(opts,m):
            emission=sum((s+t)//2 for s,t in stock)
            for frozen in range(2-emission):
                for c in range(2-emission-frozen):
                    R=sum((s+1)//2+t for s,t in stock)+c
                    if R+frozen<m+1:
                        continue
                    for p in combinations_with_replacement(range(m),2):
                        pairs=[1]*c+[4]*frozen
                        for i,(s,t) in enumerate(stock):
                            units=[1]*s+[2]*t+[3]*p.count(i)
                            pairs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                        assert len(pairs)>=2
                        checked+=1
                        if sum(sorted(pairs)[:2])>9:
                            assert c==0 and sum(s==0 for s,t in stock)>=1,(stock,p,pairs,frozen)
                            assert all(stock[i][0]==0 for i in p)
                            survive+=1
    return checked,survive

if __name__=='__main__':
    assert __debug__
    print(audit())
