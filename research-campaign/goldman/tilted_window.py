"""OpenAI Codex. Exact low order prices and interpolation checks."""
from saturated_prefix import Q,root,tangent,young,M,B,v,u,norms,prices,masses
from saturated_mean import comb,factorial

def verify():
    cap,save,_=young(M)
    assert save>0
    assert v*(cap-2)/4<Q(prices[0],1000)
    lam=Q(3,2)/v+Q(9,2)
    tangent(lam)
    assert v*v/6*2*lam**2/Q(455,100)-(v+v*v)/2<Q(prices[1],1000)
    assert v*(M-1)<1
    assert -(v+v*v)/2+(v+3*v*v)**2/(8*v*v)<Q(1,2)
    assert Q(478,1000)+Q(1,100000)<Q(1,2)
    gaps=[]
    for j,p in [(2,2),(3,4),(4,5)]:
        D=2*p-1
        b=sum(((2-Q(i,D+i))*Q(i-1,D+i-1)/(2*u))**2 for i in range(1,j+1))/j
        assert b<B
        gaps.append(Q(j-1,D+j)/v*Q(max(prices),1000))
    assert max(gaps)<Q(44,100)
    U=norms(u,False,u,B)
    limit=(1-U)/2-root(U*norms(u,True,u,B))
    assert limit>Q(447,1000)
    print('low prices, ceiling',float(max(gaps)),float(limit))
    masses()

def identities():
    count=0
    for p in range(2,21):
        for j in range(1,2+8*(2*p-1)//23):
            n=p+j
            def weight(k):
                return Q(2*k*factorial(n+p),factorial(p+k)*factorial(p-k)*factorial(j-1)*(n*n-k*k))
            for l in range(1,p+1):
                assert sum((-1)**(p-k)*weight(k)*comb(k+l-1,2*l-1) for k in range(l,p+1))==comb(n+l-1,2*l-1)
                count+=1
            for l in range(1,j+1):
                assert Q(2*p*comb(2*p+j-l,j-l),j*weight(p))==Q(comb(j-1,l-1),comb(2*p+j-1,l-1))
    print('interpolation tests',count)

if __name__=='__main__':
    assert __debug__
    verify()
    identities()
