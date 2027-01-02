"""OpenAI Codex. Residual interface modes for translated disks."""
from edge_credit import Q, box, exact, square, lru_cache
from side_disks import modes
from kink_basis import invpi


def norm(r,m):
    return r**(2*m+4)*(1 if m else 2)/(m+2)


@lru_cache(None)
def projection(r,e):
    p=e+1
    upper=norm(r,p)
    row={}
    for m,u in modes:
        if u!=e or (m+e)%2:continue
        def angular(d):
            assert d%2==1
            return Q(2 if d%4==3 else -2,d)
        a=angular(p-m)+(-1)**e*angular(p+m)
        q=p+m+2
        radial=r**(q+2)*(Q(1,q)-Q(1,q+2))
        v=invpi*exact(2*(m+1)*radial*a)
        upper-=square(v)/norm(r,m)
        row[m,e]=v*exact(1/norm(r,m))
    assert upper>0
    return upper,row


def projected(r,left,right,err):
    smooth,jump={},{}
    score=Q(0)
    for (m,e),v,h in zip(modes,left,right):
        d=err*(m+2)*r**(m+3)/2
        def interval(x):
            return box(x.lo()-d,x.hi()+d)
        x=interval(v+h*((-1)**(m+e)))
        smooth[m,e]=x
        score+=square(x)/norm(r,m)
        if m==e+1:
            jump[e]=interval(v+h)
    for e in (0,1):
        upper,row=projection(r,e)
        y=jump[e]-sum(smooth[k]*a for k,a in row.items())
        score+=square(y)/upper
    return score


if __name__=='__main__':
    assert __debug__
    from spectral_modes import projection as old, rho
    from integrated_tail import geometry
    n=0
    for e in (0,1):
        prior=old(e)[1]
        for r in [rho]+[geometry(j)[0] for j in (80,107,124,134,144)]:
            _,row=projection(r,e)
            for (m,u),x in row.items():
                # Projection scales as r^(p-m) for p=e+1.
                ref=prior[m,u,0]*exact((r/rho)**(e+1-m))
                assert x.lo()<=ref.hi() and ref.lo()<=x.hi()
                n+=1
    print(n)
