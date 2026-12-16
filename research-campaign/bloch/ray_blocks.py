"""OpenAI Codex. Exact finite harmonic block solve on the 2016 ray supports."""
from edge_credit import Q, tensor, n, exact, one, ii, square, labels, N
from gap_disks import W, shifted
from interior_rays import check,unused,flank,tip
from disk_credit import hessian
from log_cap import cap


def data(records,count):
    j,_,(z,s,o)=records[0]
    pattern=tuple(next((v for k,v,_ in records if i==k),0) for i in range(3))
    x,y,b=tensor(W,pattern)
    t=(x+y)/2
    pos,neg=(t+one)/2,(t-one)/2
    a,c=pos,neg
    beta=(x-y)/2+ii*b
    turn=ii*((-1)**o)*n[(-s-j)%3]
    factor=beta*2*turn*turn
    power=one
    values=[]
    for k in range(count):
        d=a-c
        a,c=a*pos,c*neg
        den=a-c
        assert d.lo()>0 and den.lo()>0
        values.append((factor,power,d,den))
        factor=factor*turn
        power=power*(-beta)/2
    return z,o,values


def guaranteed(records,count):
    z,o,values=data(records,count)
    coeffs=hessian(z,N-1)
    def price(i,d,r):
        h=shifted(z,-n[i]*exact(d),d,count=count,coeffs=coeffs)
        value=Q(0)
        for k,(factor,power,det,den) in enumerate(values):
            g=factor*(h[k].cc() if o else h[k])
            num=(2*square(g) if k==0 else
                 max(Q(0),(det*g*g.cc()+power*g*g).lo()))
            term=r**(2*k+4)*num/(16*(k+1)**2*(k+2)*den.hi())
            scale=10**30
            value+=Q(int(scale*term),scale)
        return value
    whole=sum(price(k,*unused) for k in range(3))
    flank_vals=[price(k,*flank) for k in range(3)]
    best=min(whole,sum(flank_vals))
    for k in range(3):
        other=sum(flank_vals)-flank_vals[k]
        if other<best:best=min(best,other+price(k,*tip))
    return best


if __name__=='__main__':
    assert __debug__
    check()
    records={}
    labels(records)
    assert len(records)==672
    v=sum(guaranteed(rec,8) for rec in records.values())
    base=Q('.000011470876517')+Q('.000000000227436')
    print(float(v),float(base+v),float(cap(base+v)),flush=True)
    assert v>Q('.000000003088036')
    assert base+v>Q('.000011474191989')
    assert cap(base+v)<Q('.471856239253')
