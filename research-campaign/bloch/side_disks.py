"""OpenAI Codex. Translate Poisson tests along an active interface."""
from edge_credit import (alpha, box, exact, Q, one, zero, ii, coefficients, N,
                         tensor, key, square, lru_cache)
from kink_basis import invpi
from local_spectrum import trace_cap

modes = [(m,e) for m in range(5) for e in range(1+(m>0))]
delta = Q('.54')
radius = Q('.107')
chart = Q('.818')
assert delta>=Q('.433')+radius and (delta+2*radius)**2<Q('.75')
assert chart**2>=Q('.25')+(delta+radius)**2

@lru_cache(None)
def moment(a,b,radius=radius):
    d=a-b
    v=radius**(a+b+2)/(a+b+2)
    if not d:return exact(v)
    if d%2==0:return zero
    return invpi*exact((2 if d%4==3 else -2)*v/d)

@lru_cache(None)
def shifted(sign,k,a,b,radius,delta):
    if not k:return moment(a,b,radius)
    c=one/2+ii*exact(sign*delta)
    return c*shifted(sign,k-1,a,b,radius,delta)+shifted(sign,k-1,a+1,b,radius,delta)

@lru_cache(None)
def terms(sign,m,e,conj,radius,delta):
    a=ii if e else one
    if conj:a=a.cc()
    def calc(k):
        def integral(x,y):
            return shifted(sign,k,y,x,radius,delta) if conj else shifted(sign,k,x,y,radius,delta)
        v=-a*integral(m+1,0)-a.cc()*integral(1,m)*(m+1)
        if m:v+=a.cc()*integral(0,m-1)*exact(m*radius**2)
        return v/2
    return [calc(k) for k in range(N)]

@lru_cache(None)
def tail(word):
    from math import isqrt
    z=key(word)[1][0]
    z2=(z*z.cc()).lo()
    a=Q(isqrt(int(z2*10**12)),10**6)
    assert a*a<=z2 and a<=1
    bounds=[]
    for j in range(83,100):
        r=Q(j,100)
        cap=r*(alpha.hi()+r**3)/(1+alpha.hi()*r**3)
        if cap<a:
            mx=(1+cap)/((1-r*r)*(a-cap))
            bounds.append(mx*(chart/r)**N/(1-chart/r))
    return min(bounds,default=None)

def half(weights,p,w,l,sign,radius=radius,delta=delta):
    if not any(p):return [zero]*len(modes)
    o,g=coefficients(w,l)
    x,y,b=tensor(weights,p)
    t,d=(x+y)/2-one,(y-x)/2-ii*b*((-1)**o)
    values=[]
    for m,e in modes:
        v,h=(sum(a*b for a,b in zip(g,terms(sign,m,e,j,radius,delta))) for j in (0,1))
        values.append(t*v+d*h)
    return values

def side(weights,p,q,w,u,l):
    cap=max(trace_cap(weights,p),trace_cap(weights,q))
    bounds=[tail(v) for v,a in ((w,p),(u,q)) if any(a)]
    if None in bounds or not bounds:return Q(0)
    err=max(bounds)*(cap-1)
    total=Q(0)
    for sign in (-1,1):
        left=half(weights,p,w,l,sign)
        right=half(weights,q,u,l,sign)
        for (m,e),v,h in zip(modes,left,right):
            price=v+h*((-1)**(m+e))
            d=err*(m+2)*radius**(m+3)/2
            energy=radius**(2*m+4)*(1 if m else 2)/(m+2)
            total+=square(price+box(-d,d))/(energy*cap)
    return total
