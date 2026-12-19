"""OpenAI Codex. Exact Schur complement after fixing the two degree-four stars."""
from math import lcm
from itertools import product

def patterns(counts,h):
    options=[]
    for a,n in enumerate(counts):
        options.append([(i,j,k) for i in range(min(n,a and h)+1)
                        for j in range(min(n-i,a and h)+1)
                        for k in range(min(n-i-j,h-i,h-j)+1 if a>=2 else 1)])
    for parts in product(*options):
        if sum(i+k for i,j,k in parts)!=h or sum(j+k for i,j,k in parts)!=h:
            continue
        if parts>tuple((j,i,k) for i,j,k in parts):
            continue
        yield parts

def test(counts,e,parts,target):
    # target in thousandths
    D=[24000-target-4000*i for i in range(4)]
    assert min(D)>0
    scale=lcm(4,*D)
    inv=[1000*scale//v for v in D]
    G=[[0]*3 for _ in range(3)]
    u=[0]*3
    den=(22+e)*scale//4
    assert 4*den==(22+e)*scale
    for a,(n,(i,j,k)) in enumerate(zip(counts,parts)):
        for count,b,c in [(n-i-j-k,0,0),(i,1,0),(j,0,1),(k,1,1)]:
            if not count: continue
            d=a-b-c
            assert d>=0
            w=count*inv[d]
            den+=w*d*d
            for r,x in enumerate((1,b,c)):
                u[r]+=w*d*x
                for s,y in enumerate((1,b,c)):
                    G[r][s]+=w*x*y
    L=den*scale
    P=[[den*G[i][j]-u[i]*u[j] for j in range(3)] for i in range(3)]
    S=L-P[0][0]
    if S<=0:return False
    def entry(i,j):
        v=(24000-target if i==j else 4000*e)
        return S*(v*L-16000*P[i][j])-1000*(L-4*P[0][i])*(L-4*P[0][j])
    x=entry(1,1)
    return x>0 and x*entry(2,2)>entry(1,2)**2

if __name__=='__main__':
    assert __debug__
    from price_shift import inputs
    from collections import Counter
    records=list(inputs(30))
    for index,counts,total,target in [(9,(0,4,3,14),315,9641),(14,(1,3,2,15),195,9644)]:
        assert Counter(x for x,_ in records[index][0])==Counter(dict(enumerate(counts+(2,))))
        cases=[(e,p) for e in (0,1) for p in patterns(counts,4-e)]
        lo,hi=9300,12000
        while hi-lo>1:
            mid=(lo+hi)//2
            if all(test(counts,e,p,mid) for e,p in cases):lo=mid
            else:hi=mid
        assert len(cases)==total and lo==target
        assert all(test(counts,e,p,target) for e,p in cases)
        print(counts,len(cases),lo,next((e,p) for e,p in cases if not test(counts,e,p,hi)))
