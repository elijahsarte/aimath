"""OpenAI Codex. Use a compact trial in the true metric on the translated disks."""
from edge_credit import Q, rho, box, exact
from metric_price import tests, AG, energy, SCALE
from kink_reprice import W
from side_disks import modes, half, trace_cap
from side_kinks import projection, norm, projected
from integrated_tail import geometry
from positive_chart import midpoint, translated


def trial(weights,p,q,w,u,l,r,left,right,err):
    smooth,jump={},{}
    for (m,e),v,h in zip(modes,left,right):
        d=err*(m+2)*r**(m+3)/2
        def interval(x):
            return box(x.lo()-d,x.hi()+d)
        smooth[m,e]=interval(v+h*((-1)**(m+e)))
        if m==e+1:
            jump[e]=interval(v+h)
    def mid(z):
        return (z.lo()+z.hi())/2
    a={k:mid(v)/norm(r,k[0]) for k,v in smooth.items()}
    b={}
    for e in (0,1):
        upper,row=projection(r,e)
        b[e]=(mid(jump[e])-sum(mid(smooth[k])*mid(v) for k,v in row.items()))/upper
        for k,v in row.items():
            a[k]-=mid(v)*b[e]
    def scaled(k,x):
        return round(x*SCALE*r**(k+1))
    values={(m,e,0):scaled(m,x) for (m,e),x in a.items()}
    bends={e:scaled(e+1,x) for e,x in b.items()}
    L=dict(values)
    R={k:v*(-1)**(k[0]+k[1]) for k,v in values.items()}
    for e,x in bends.items():
        L[e+1,e,0]+=x
        R[e+1,e,0]+=x
    def pay(z,v,m):
        return (z*exact(v/(SCALE*r**(m+1)))).lo()
    f=sum(pay(smooth[m,e],x,m) for (m,e,j),x in values.items())
    f+=sum(pay(jump[e],x,e+1) for e,x in bends.items())
    E=(energy(weights,p,w,l,L)+energy(weights,q,u,l,R))*(r/rho)**2
    assert E>=0
    if E<=0 or f<=0:return Q(0)
    price=f*f/E
    return Q(price.numerator*SCALE//price.denominator,SCALE)


def side_metric(weights,p,q,w,u,l):
    cap=max(trace_cap(weights,p),trace_cap(weights,q))
    total=Q(0)
    r,d,_=geometry(144)
    err=max(translated(v,144)*(trace_cap(weights,a)-1) if any(a) else Q(0)
            for v,a in ((w,p),(u,q)))
    for sign in (-1,1):
        left=half(weights,p,w,l,sign,r,d)
        right=half(weights,q,u,l,sign,r,d)
        total+=max(projected(r,left,right,err)/cap,
                   trial(weights,p,q,w,u,l,r,left,right,err))
    return total


if __name__=='__main__':
    assert __debug__
    gain=Q('.000009876247806')
    extra=tests(W,rescale=True,translated=side_metric,midpoint=midpoint)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra>Q('.000001590118081')
    assert gain+extra>Q('.000011466365887')
    assert AG/(1+gain+extra)<Q('.471856242977')
