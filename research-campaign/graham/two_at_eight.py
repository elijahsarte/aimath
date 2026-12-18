"""OpenAI Codex. Enumerate residual inequalities and the four-offer price test."""
from itertools import product, combinations_with_replacement

def check():
    cases=[]
    for e,h,z,b,c in product(range(8),repeat=5):
        if e+h+z+b+c>7 or (c and e+h+b+c>6):
            continue
        for s in range(e+1):
            for d in range(2*(e-c-z-s-h)-3):
                if 2*e>2*h+s+2*z+d+b+e*c:
                    continue
                assert h==z==s==0
                assert (not c and e+b>=6 and b>=4) or (c==2 and e==4 and b==d==0)
                cases.append((e,b,c,d))
    print(cases)
    counts=[0,0]
    for m in range(1,5):
        for p in combinations_with_replacement(range(m),4):
            if len(set(p))!=m:
                continue
            for empty in range(-1,m):
                prices=[]
                for i in range(m):
                    units=[1+(i==empty)]+[3]*p.count(i)
                    prices.extend(a+b for a,b in zip(units[::2],units[1::2]))
                costly=sum(sorted(prices)[:2])>10
                assert costly==(m==1 and empty==0)
                counts[costly]+=1
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
