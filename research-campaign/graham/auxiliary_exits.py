"""OpenAI Codex. Check the two fixed gateway price bound."""
from itertools import product

def verify():
    options=[(s,t) for s in (0,1,3) for t in range(4-s)]
    cases=0
    for m in range(2,6):
        for stock in product(options,repeat=m):
            R=sum((s+1)//2+t for s,t in stock)
            a=sum(s==0 for s,t in stock[:2])
            for frozen in (0,1):
                if frozen+sum((s+t)//2 for s,t in stock)>1:
                    continue
                for q in range(2,5):
                    if R+q<m+3-frozen:
                        continue
                    prices=[]
                    for i in range(q+1):
                        pairs=[4]*frozen
                        for j,(s,t) in enumerate(stock):
                            extras=(i,q-i)[j] if j<2 else 0
                            units=[1]*s+[2]*t+[3]*extras
                            pairs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                        assert len(pairs)>=2
                        prices.append(sum(sorted(pairs)[:2]))
                    assert min(prices)<=8+2*a
                    cases+=1
    return cases

if __name__=='__main__':
    assert __debug__
    print(verify())
