"""Cross-edge test functions with orthogonal radial derivatives."""
from functools import lru_cache
from math import comb
from edge_credit import (rho,ii,one,zero,moment,exact,Q,box,square,
                         lower,tensor,coefficients,N,W)

@lru_cache(None)
def shifted(k,a,b):
    if not k:return moment(a,b)
    return shifted(k-1,a,b)/2+shifted(k-1,a+1,b)

@lru_cache(None)
def polynomial(m,j):
    q=tuple((-1)**(j-k)*comb(j,k)*comb(m+1+j+k,j) for k in range(j+1))
    for i in range(j+1):
        val=sum(Q(a*b,m+2+r+s) for r,a in enumerate(q)
                for s,b in enumerate(q if i==j else polynomial(m,i)[0]))
        assert val==(Q(1,m+2+2*j) if i==j else 0)
    f=tuple(Q(a,k+1) for k,a in enumerate(q))
    return q,(sum(f),)+tuple(-a for a in f),max(comb(m+1+j,k) for k in range(j+1))

@lru_cache(None)
def terms(m,e,j,conj):
    q,f,_=polynomial(m,j)
    a=ii if e else one
    if conj:a=a.cc()
    def calc(k):
        def integral(x,y):
            return shifted(k,y,x) if conj else shifted(k,x,y)
        u=-sum((a*integral(m+1+r,r)+a.cc()*integral(1+r,m+r))*exact(v/rho**(2*r))
               for r,v in enumerate(q))
        if m:
            u+=a.cc()*sum(integral(r,m-1+r)*exact(m*v*rho**(2-2*r))
                          for r,v in enumerate(f))
        return u/2
    return [calc(k) for k in range(N)]

modes=[(m,e,j) for m in range(9) for e in range(1+(m>0)) for j in range(6-m//2)]

@lru_cache(None)
def gradients(word,l):
    o,g=coefficients(word,l)
    return o,[(sum(x*y for x,y in zip(g,terms(m,e,j,0))),
               sum(x*y for x,y in zip(g,terms(m,e,j,1)))) for m,e,j in modes]

def half(weights,p,word,l):
    if not any(weights[abs(i)] for i in p):return [zero]*len(modes)
    o,values=gradients(word,l)
    x,y,b=tensor(weights,p)
    t=(x+y)/2-one
    d=(y-x)/2-ii*b*((-1)**o)
    return [t*g+d*h for g,h in values]

def radial(weights,p,q,w,w2,l,tail):
    left=half(weights,p,w,l)
    right=half(weights,q,w2,l)
    v=0
    for (m,e,j),b,c in zip(modes,left,right):
        err=Q('.025')*tail*(m+2)*rho**(m+3)*polynomial(m,j)[2]/2
        energy=rho**(2*m+4)*(1 if m else 2)/(m+2+2*j)
        f=b+c*((-1)**(m+e))
        v+=square(f+box(-err,err))/(Q('1.025')*energy)
    return v

if __name__=='__main__':
    assert __debug__
    c=lower(W,radial)
    print(len(modes),float(c),float(Q('.471861653452682')/(1+Q('.00000572559089')+c)))
    assert W==[0,3863,3777,1377,0,1983,3411,0]
    assert c>Q(".00000020751708")
    assert Q('.471861653452682')/(1+Q('.00000572559089')+c)<Q('.471858853864')
    from local_price import price,incidence
    scaled=[0,3987,3898,1421,0,2046,3520,0]
    gain,_=price(scaled,incidence())
    c=lower(scaled,radial)
    print(float(c),float(gain+c),float(Q('.471861653452682')/(1+gain+c)),flush=True)
    # Additional endpoint certification by OpenAI Codex.
    assert c>Q('.00000022124130')
    assert gain+c>Q('.00000594318325')
    assert Q('.471861653452682')/(1+gain+c)<Q('.47185884911')
