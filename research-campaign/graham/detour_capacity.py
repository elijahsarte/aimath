"""OpenAI Codex. Recompute short-branch charges and detour packet prices."""
from itertools import product

def test():
    rows=prices=0
    for m in range(1,7):
        # Initial stock, receipts. An emitting gateway has at most three.
        options=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for state in product(options,repeat=m):
            out=sum((s+t)//2 for s,t in state)
            if out>1:
                continue
            total=sum((s+1)//2+t for s,t in state)
            assert total+1-out<=m+2
            rows+=1
            if total!=m+2:
                continue
            i,= [k for k,(s,t) in enumerate(state) if s+t>=2]
            s,t=state[i]
            assert s+t==3 and t>=2
            for k,(a,b) in enumerate(state):
                if k==i:
                    continue
                assert a+b==1
                cost=s+2*(t-1)+a+2*b+3
                assert s+t-1==a+b+1==2
                assert cost==9-s-a<=9 and (cost<=8 or s==a==0)
                prices+=1
    for h in range(6,40):
        for far in range(h):
            for exceptional in range(far+2,h):
                assert exceptional-far>=2
                assert h+2>=9 or 1+3*(exceptional-far)>h
    return rows,prices

if __name__=='__main__':
    assert __debug__
    print(test())
