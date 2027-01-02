"""OpenAI Codex. Rational spectral certificates for conditional Gram matrices."""
from fractions import Fraction as Q
from collections import Counter

def margin(counts,lam,t,alpha):
    c=[0,t,2*t,1+2*t,1+3/t]
    D=[24-lam-4*x for x in c]
    assert min(D)>0
    z=[x+i for i,x in enumerate(c)]
    loss=sum(n*((1-alpha*y)**2/x+alpha**2*y/4)
             for n,x,y in zip(counts,D,z))
    return 1-loss

def check():
    from price_shift import inputs
    for s in range(1,70):
        for delta in range(1,s):
            for m in range(1,delta*s//2+1):
                assert (s*delta-m<=4*delta**2)==(m>=delta*(s-4*delta))
    # A family of exact sharpness witnesses at order 23.
    for m in range(28,31):
        edges=[(i,j)for i in range(4)for j in range(4,8)]
        edges+=[(i,i+1)for i in range(8,8+m-16)]
        assert len(edges)==m
        v=[1]*4+[-1]*4+[0]*15
        for i in range(23):
            neighbors=[j if i==k else k for j,k in edges if i in (j,k)]
            assert len(neighbors)<=4
            assert 24*v[i]-sum(v)+4*sum(v[j]for j in neighbors)==8*v[i]
    records=list(inputs(30))
    for index,counts in [(9,[0,4,3,14,2]),(14,[1,3,2,15,2])]:
        r,K,_,_=records[index]
        assert Counter(x for x,_ in r)==Counter({i:n for i,n in enumerate(counts)})
        assert Counter(x for n,x,*_ in K for _ in range(n))==Counter(x for x,_ in r)
        gain=margin(counts,Q(939,100),Q(663,500),Q(1879,12500))
        assert gain>Q(68,1000000)
        print('PASS',index,gain)
        target=Q(9391 if index==9 else 9408,1000)
        weight=(20-target)/8-Q(1,10**6)
        surplus=margin(counts,target,weight,1/(4+2*weight))
        assert surplus>Q(8 if index==9 else 86,10**6)
        print('refined',index,target,surplus)

if __name__=='__main__':
    assert __debug__
    check()
