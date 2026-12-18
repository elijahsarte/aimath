"""OpenAI Codex. Exact pole and output identities for the multi-input argument."""
from fractions import Fraction as Q
from math import comb


def mul(a,b):
    r,i=a
    s,j=b
    return r*s-i*j,r*j+i*s


def norm(a):
    return sum(u*u for u in a)


def div(a,b):
    return tuple(u/norm(b) for u in mul(a,(b[0],-b[1])))


def pole(x,y,r):
    # The two masses make r^2 the unique zero of b.
    m=(r*r-x*x)/(y*y-x*x)
    assert 0<m<1
    data=((x,m,(Q(3,5),Q(4,5))),(y,1-m,(Q(-5,13),Q(12,13))))
    for a,v,h in data:
        for s in (a,-a):
            if s==-1:  # The fixed pole is excluded from the sign assertion.
                continue
            b=v*(1+s)
            assert b>0
            for modified in (False,True):
                z=tuple(u*b for u in h)
                if s<0 and not modified:
                    z=tuple(w-u*v*(1-a) for w,u in zip(z,h))
                residue=(norm(z)-b*b)/(2*(s+1)*b)
                assert residue==(-v/2 if s<0 and not modified else 0)
    for s in (r,-r):
        assert sum(v/(s*s-a*a) for a,v,_ in data)==0
        derivative=-sum(v/(s*s-a*a)**2 for a,v,_ in data)
        c=tuple(2*s*(s+1)*sum(v*h[i]/(s*s-a*a) for a,v,h in data)
                for i in range(2))
        d=(s+3,s**2-1)
        residue=norm(tuple(u+w for u,w in zip(c,d)))/(8*s*s*(s+1)**2*derivative)
        assert residue<=0
        for t in (Q(1),Q(3,2),Q(11)):
            for n in (4,10,17):
                partial=sum((1+s)**j/(1+t)**(j+1) for j in range(n))
                assert 1/(t-s)==partial+((1+s)/(1+t))**n/(t-s)
    # On the imaginary axis qC and qC^# are conjugates.
    q=div((-1,r),(0,2*r))
    factor=mul((0,2*r),(1,r))
    vals=[]
    for sign in (1,-1):
        c=tuple(sum(v*h[i]*sign**i/(-r*r-a*a) for a,v,h in data)
                for i in range(2))
        vals.append(mul(q,mul(factor,c)))
    assert vals[0]==(vals[1][0],-vals[1][1])
    assert mul(q,(1,r))==(0,(1+r*r)/(2*r))


def transfer(p,k,n):
    t=Q(n,p)
    x=Q(k,p)
    T=(t-1)/(t+1)
    e=(1-x)/(1+x)
    geo=2+(1-T)*e/(1+e*T)
    assert geo==2+(1-x)/(t+x)
    B=2*t*(t+1)/(t*t-x*x)
    assert B==geo+(1+x)/(t-x)
    a=lambda j: Q(comb(2*p,p-k-j),comb(2*p,p-k)) if j<=p-k else Q(0)
    r=lambda j: Q(comb(n+p-1-j,2*p),comb(n+p-1,2*p)) if j<n-p else Q(0)
    assert 2+sum((-1)**(j-1)*a(j)*(r(j-1)-r(j)) for j in range(1,p-k+1))==geo


if __name__=='__main__':
    assert __debug__
    poles=rows=0
    for i in range(1,20):
        for j in range(i+1,21):
            for u in (1,2,3):
                pole(Q(i,20),Q(j,20),Q((4-u)*i+u*j,80))
                poles+=1
    for p in range(2,41):
        for k in range(1,p+1):
            for n in (p+1,p+3,2*p,7*p):
                transfer(p,k,n)
                rows+=1
    print(poles,'pole systems and',rows,'transfers passed')
