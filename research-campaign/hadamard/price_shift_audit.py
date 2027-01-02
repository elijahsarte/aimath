"""OpenAI Codex. Direct contrast-price identities on complete finite graphs."""
from itertools import combinations

def verify():
    assert __debug__
    count=0
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            edges=[e for i,e in enumerate(pairs)if mask>>i&1]
            d=[sum(i in e for e in edges)for i in range(n)]
            if max(d)>3:continue
            m=len(edges)
            S=11
            r=[4*(i%3)-1 for i in range(n)]
            q=[(mask*(i+7)+3*i*i)%41-20 for i in range(n)]
            beta=sum(x for x,a in zip(q,d)if a)//sum(a>0 for a in d)
            v=[x-beta if a else 0 for x,a in zip(q,d)]
            def quad(x,y):
                return sum((24+4*a)*b*c for a,b,c in zip(d,x,y))-sum(x)*sum(y)
            def lin(x):
                return S*sum(a*b for a,b in zip(r,x))
            score=m*(n*S*S+quad(q,q)-2*lin(q))
            cross=m*(quad(q,v)-lin(v))
            square=m*quad(v,v)
            cost=2*m*m*sum((q[i]-q[j])**2 for i,j in edges)
            for k in (1,7,512):
                z=[k*x+y for x,y in zip(q,v)]
                full=n*(k*S)**2-2*k*lin(z)+24*sum(x*x for x in z)-sum(z)**2
                full+=8*sum(z[i]*z[j]for i,j in edges)
                assert m*m*full==m*(k*k*score+2*k*cross+square)-2*(k+1)**2*cost
                count+=1
    print('PASS',count)
if __name__=='__main__':verify()
