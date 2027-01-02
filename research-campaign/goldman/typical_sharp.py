"""Sharp transfer threshold via first-order real slit perturbation."""
from fractions import Fraction as Q
from math import comb

def ratio(x):
    r=x/(2-x)
    return 1/(1-r)**2-2-1/(4*r)

def charge(p,k):
    t=p-k
    d=[0]+[comb(2*p,p-l)*l//p for l in range(t,p+1)]
    assert d[-1]==1
    return d,4*sum((i-1)*d[i] for i in range(3,k+2))-4*d[2]-d[1]

def slope(d,X):
    # Coefficients of (1-z)^2/(1+Xz+z^2)
    h=[Q(1),-X-2]
    for i in range(2,len(d)-1):
        h.append(-X*h[-1]-h[-2]+int(i==2))
    return -d[1]+h[1]*d[2]+sum(d[i]*abs(h[i-1]) for i in range(3,len(d)))

def check():
    assert ratio(Q(556,1000))<0<ratio(Q(557,1000))
    passed=failed=0
    for p in range(3,71):
        prev=False
        for k in range(2,p):
            d,v=charge(p,k)
            assert slope(d,Q(2))==v
            assert not prev or v>0
            prev=v>0
            if prev:
                q=10
                while slope(d,2-Q(1,q))<=0:
                    q*=10
                    assert q<=10**12
                failed+=1
            else:
                passed+=1
        assert prev==(p>=5)
    print(passed,'passing columns,',failed,'positive slit slopes')

if __name__=='__main__':
    check()
