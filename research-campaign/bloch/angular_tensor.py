"""OpenAI Codex. Anisotropic angular energy has only one surviving frequency."""
from fractions import Fraction as Q

def gradient(m,e):
    a=(1-e,e)
    b=(1-e,-e)
    if m:yield 0,m-1,m*b[0],m*b[1]
    yield m+1,0,-a[0],-a[1]
    yield 1,m,-(m+1)*b[0],-(m+1)*b[1]

def pair(u,v,conjugate):
    x=y=Q(0)
    for p,q,a,b in gradient(*u):
        for s,t,c,d in gradient(*v):
            if conjugate:s,t,d=t,s,-d
            if p+s!=q+t:continue
            x+=Q(a*c-b*d,2*(1+p+s))
            y+=Q(a*d+b*c,2*(1+p+s))
    return x,y

def checks():
    modes=[(m,e) for m in range(16) for e in range(1+(m>0))]
    for u in modes:
        for v in modes:
            m,e=u
            n,f=v
            x,y=pair(u,v,False)
            expected=[(1,0),(0,-1),(-1,0)][e+f] if m==n==1 else (0,0)
            assert (6*x,6*y)==expected
            z=Q(1+(m==0),m+2) if u==v else Q(0)
            assert pair(u,v,True)[0]==z
    return len(modes)**2

def least_factor():
    from local_spectrum import trace_cap,labels
    from kink_reprice import W
    rec={}
    patterns=labels(rec)
    assert set(rec)==set(patterns)
    caps={trace_cap(tuple(W),tuple(next(iter(t),0) for t in pattern))
          for pattern in patterns.values()}
    assert all(1<c<=Q('1.025') for c in caps)
    return min(4/(3+1/c**2) for c in caps)

if __name__=='__main__':
    assert __debug__
    factor=least_factor()
    assert factor>Q('1.0005414')
    print(checks(),float(factor))
