"""OpenAI Codex. Additional credit independent of the edge-selection outcome."""
from edge_credit import Q, n, zero, ii, exact, square, labels, N
from gap_disks import geometry, shifted, W, AG
from disk_credit import tensor, hessian, rt
from local_spectrum import trace_cap

unused=Q('.579'),Q('.0789')
flank=Q('.556'),Q('.097')
tip=Q('.763'),Q('.1179')

def disks(touched):
    if not touched:return [unused]*3
    return [tip if touched=={i} else flank for i in range(3)]

def check():
    for mask in range(8):
        touched={i for i in range(3) if (mask>>i)&1}
        if touched:
            c,_,r=geometry(touched)
        else:
            c,r=zero,Q('.5')
        previous=[(c,r)]
        for i in touched:
            for y,t in [('0','.433'),('.577','.144'),('.769','.048')]:
                for sign in (-1,1):
                    previous.append((n[i]*(exact(Q('.5'))+ii*exact(Q(y)*sign)),Q(t)))
        for k,(d,t) in enumerate(disks(touched)):
            v=-n[k]*exact(d)
            assert Q('.5')-d/2>t
            for u,s in previous:
                w=v-u
                assert (w*w.cc()).lo()>(t+s)**2,(mask,k,t,s)
            previous.append((v,t))

def guaranteed(records):
    j,_,(z,s,o)=records[0]
    pattern=tuple(next((v for k,v,_ in records if i==k),0) for i in range(3))
    a,b=tensor(W,pattern)
    v=square(a)+square(b)
    coeffs=hessian(z,N-1)
    def price(k,d,r):
        h=shifted(z,-n[k]*exact(d),d,coeffs=coeffs)
        c=-n[(s+j)%3]*(h[0].cc() if o else h[0])
        u=square(a*c-b*c.imag()*rt/3)*r**4/16
        return u+v*sum(max(Q(0),(h[i]*h[i].cc()).lo())*r**(2*i+4)/
                       (16*(i+1)**2*(i+2)) for i in range(1,len(h)))
    whole=sum(price(k,*unused) for k in range(3))
    flank_vals=[price(k,*flank) for k in range(3)]
    best=min(whole,sum(flank_vals))
    for k in range(3):
        other=sum(flank_vals)-flank_vals[k]
        if other<best:
            best=min(best,other+price(k,*tip))
    return best/trace_cap(tuple(W),pattern)

if __name__=='__main__':
    assert __debug__
    check()
    records={}
    labels(records)
    assert len(records)==672
    v=sum(guaranteed(rec) for rec in records.values())
    base=Q('.000011470774750')
    print(float(v),float(base+v),float(AG/(1+base+v)),flush=True)
    assert v>Q('.000000003060075')
    assert base+v>Q('.000011473834825')
    assert AG/(1+base+v)<Q('.471856239453')
