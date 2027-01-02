"""OpenAI Codex. Price explicit polynomial gradient tests in the exact tensor metric."""
from kink_basis import (half, basis, polynomial, Q, rho, panel, norm, AG, invpi,
                        exact, box, lru_cache)
from local_spectrum import (trace_cap, tensor, labels, key, credit, edges, select)
from edge_credit import coefficients, ii
from strip_certs import S
from collections import defaultdict
from math import lcm

SCALE = 10**22
POLY = lcm(*range(1,11))
AREA = 10**50


def trial(forcing, kink):
    smooth = {k:v*exact(1/norm(*k)) for k,v in forcing.items()}
    amplitudes = {}
    for e in (0,1):
        vectors, shifts = panel(e,8)
        rhs = [kink[e,i]-sum(forcing[k]*v for k,v in row.items())
               for i,row in enumerate(vectors)]
        for i,(d,transform) in enumerate(shifts):
            for j,t in transform:
                rhs[j] = rhs[j]-t*rhs[i]
        for i in reversed(range(8)):
            d,transform = shifts[i]
            a = rhs[i]*exact(1/d)
            for j,t in transform:
                a = a-t*amplitudes[e,j]
            amplitudes[e,i] = a
            for k,v in vectors[i].items():
                smooth[k] = smooth[k]-a*v
    # Signed integer coefficients multiplying the gradient divided by rho^(m+1).
    def integer(x,m):
        return round(Q(x.x,S)*SCALE*rho**(m+1))
    return ({k:integer(v,k[0]) for k,v in smooth.items()},
            {k:integer(v,k[0]+1) for k,v in amplitudes.items()})


def gradient(values):
    # Cartesian real and imaginary parts of complex monomial coefficients.
    out = defaultdict(lambda:[0,0])
    for (m,e,j),a in values.items():
        if not a:continue
        q,f,_ = polynomial(m,j)
        sign = 1-2*e
        if m:
            for k,v in enumerate(f):
                assert POLY%v.denominator==0
                out[k,m-1+k][e] += m*a*sign*int(v*POLY)
        for k,v in enumerate(q):
            out[m+1+k,k][e] -= a*v*POLY
            out[1+k,m+k][e] -= a*v*sign*POLY
    return [(i,j,x,y) for (i,j),(x,y) in out.items() if x or y]


@lru_cache(None)
def unit(a,b):
    # Half disk, normalized by 2 pi. Return floor with a two-unit remainder.
    d = a-b
    r = Q(1,a+b+2)
    if d==0:return int(AREA*r/2)
    if d%2==0:return 0
    x = invpi*exact(r*(1 if d%4==3 else -1)/d)
    y = x.lo()*AREA
    value = y.numerator//y.denominator
    assert x.hi()*AREA <= value+2
    return value


def integrals(values):
    v = gradient(values)
    mass = real = imag = err = 0
    for idx,(i,j,x,y) in enumerate(v):
        for k,l,u,w in v[:idx+1]:
            n = 1 if (i,j)==(k,l) else 2
            t = n*unit(i+k,j+l)
            real += t*(x*u-y*w)
            imag += t*(x*w+y*u)
            mass += n*unit(i+l,j+k)*(x*u+y*w)
            err += 2*n*(abs(x)+abs(y))*(abs(u)+abs(w))
    f = rho*rho/(AREA*(SCALE*POLY)**2)
    return [box((v-err)*f,(v+err)*f) for v in (mass,real,imag)]


def energy(weights,p,w,l,values):
    mass,real,imag = integrals(values)
    x,y,b = tensor(weights,p)
    o = coefficients(w,l)[0] if any(p) else key(w)[1][2]
    return ((x+y)*mass/2+(y-x)*real/2-b*imag*((-1)**o)).hi()


def pair_price(weights,p,q,w,u,l,*,rescale=False,midpoint=None):
    left,err1 = half(weights,p,w,l)
    right,err2 = half(weights,q,u,l)
    if midpoint is not None:
        err1 = midpoint(w)*(trace_cap(weights,p)-1) if any(p) else Q(0)
        err2 = midpoint(u)*(trace_cap(weights,q)-1) if any(q) else Q(0)
    allowance = max(err1,err2)
    forcing,kink = {},{}
    for (m,e,j),b,c in zip(basis,left,right):
        err = allowance*(m+2)*rho**(m+3)*polynomial(m,j)[2]/2
        pair = b+c*((-1)**(m+e))
        forcing[m,e,j] = box(pair.lo()-err,pair.hi()+err)
        if m==e+1 and j<8:
            t = b+c
            kink[e,j] = box(t.lo()-err,t.hi()+err)
    a,d = trial(forcing,kink)
    L,R = dict(a),{k:v*(-1)**(k[0]+k[1]) for k,v in a.items()}
    for (e,j),v in d.items():
        L[e+1,e,j] += v
        R[e+1,e,j] += v
    def pay(y,v,m):
        return (y*exact(v/(SCALE*rho**(m+1)))).lo()
    force = sum(pay(forcing[k],v,k[0]) for k,v in a.items())
    force += sum(pay(kink[k],v,k[0]+1) for k,v in d.items())
    price = energy(weights,p,w,l,L)+energy(weights,q,u,l,R)
    assert price>=0
    original = max(Q(0),2*force-price)
    if rescale and force>0 and price>0:
        # Trial multiplied by force/price. Round the certified credit
        # down before summing to avoid multiplying large denominators.
        v = force**2/price
        assert v>=original
        return max(original,Q(v.numerator*SCALE//v.denominator,SCALE))
    return original


def tests(weights,*,rescale=False,translated=False,midpoint=None,selector=select):
    weights = tuple(weights)
    records = {}
    lab = labels(records)
    patterns = {k:tuple(next(iter(t),0) for t in pat) for k,pat in lab.items()}
    assert all(len(t)<=1 for a in lab.values() for t in a)
    caps = {k:trace_cap(weights, pat) for k,pat in patterns.items()}
    center = {k:credit(weights,v,16)/caps[k] for k,v in records.items()}
    pairs = {}
    for p,q,w,u,l in edges():
        raw = pair_price(weights,p,q,w,u,l,rescale=rescale,midpoint=midpoint)
        if callable(translated):
            raw += translated(weights,p,q,w,u,l)
        elif translated:
            from side_disks import side
            raw += side(weights,p,q,w,u,l)
        for j in range(3):
            for sign in (-1,1):
                def image(v):
                    return key(tuple((j+sign*t)%3 for t in v))[0]
                pair = tuple(sorted((image(w),image(u))))
                pairs[pair] = max(pairs.get(pair,0),raw)
    return selector(center,pairs)


if __name__ == '__main__':
    assert __debug__
    from projected_price import W
    gain = Q('.00000991384115')
    extra = tests(W)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra > Q('.000001115644585')
    assert gain+extra > Q('.000011029485735')
    assert AG/(1+gain+extra) < Q('.471856449119')
