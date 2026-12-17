"""OpenAI Codex. Weighted Hardy curvature bound by exact interval arithmetic."""
from math import isqrt
from fractions import Fraction as Q
from mirrored_shift import geometry, rows_from_reflection, s
from rotated28 import I


def mul(z,w):
    x,y=z
    u,v=w
    return x*u-y*v,x*v+y*u


def scale(z,c):
    return z[0]*c,z[1]*c


def add(z,w):
    return z[0]+w[0],z[1]+w[1]


def conj(z):
    return z[0],-z[1]


def norm(z):
    x,y=z
    return x*x+y*y


def lower_abs(z):
    return Q(isqrt(max(0,norm(z).a)*10**24//1),10**12)


def hardy(endpoints,b,c,d,lamb,r,slope):
    assert 0<b<1 and lamb>0
    D=s.A0[1]
    S=s.S
    u,v=(tuple(I(min(vals),max(vals)) for vals in zip(*endpoints,strict=True)))
    a=1-b*b
    h=S*S+D*D+2*S*D*v
    y=h/(b*b)
    assert 0<y.a<=y.b<1
    L=S/a
    M=scale((S+D*v,-D*u),-L*S/h)
    q=add((1,0),add(add(c,d),r))
    assert norm(q)>0
    inv=scale(conj(q),1/norm(q))
    H=mul(M,inv)
    G=mul(add((L,0),mul(scale(add(add(c,scale(d,2)),slope),-1),H)),inv)
    tail=(norm(add(G,scale(H,3+y/(1-y))))+y*norm(H)/((1-y)*(1-y)))*y*y*y/(1-y)
    energy=(1-a*a)*(1+norm(c)/y)+norm(d)/(y*y)
    spread=add(slope,scale(r,-(3+y/(1-y))))
    energy+=(1-y)/(y*y*y)*(norm(r)+(1-y)*(1-y)/y*norm(spread))
    U=add(G,scale(H,2))
    delta=add(scale(conj(U),y*y/(2*lamb)),scale(d,-a))
    penalty=max(0,lower_abs(delta)-a*b*b*y.b)
    gain=a*add(G,mul(c,add(G,H)))[0]+tail/(4*lamb)+lamb*energy
    return (gain+norm(U)*y*y/(4*lamb)-lamb*penalty**2/(y*y)).b


def arc(rows,i,params,n):
    (q,t),_=rows[i]
    (r,v),_=rows[i+1]
    assert q==r and 0<=t<v<=1 and n>0
    b,x,y,z,w,lamb,m,h,p,f=params
    us=[geometry(q,t+(v-t)*k/n)[0] for k in range(n+1)]
    return max(hardy(pair,b,(x,y),(z,w),lamb,(m,h),(p,f)) for pair in zip(us,us[1:]))


def grid():
    assert s.GRID==64 and s.A0[0]==0
    rows=rows_from_reflection([None]*256)
    assert len(rows)==508
    return rows


def params(i):
    if i in (112,141):
        raw='0.885343 0.950357 -0.003099 0.817856 -0.002846 0.196752 2.187963 -0.023890 11.453446 -0.171516'
    else:
        assert i in (269,492)
        raw='0.824239 0.887825 0.023919 0.663734 0.026267 0.126479 0.653886 0.113082 2.605830 0.537713'
    return [(-1 if i in (141,492) and j in (2,4,7,9) else 1)*Q(t)
            for j,t in enumerate(raw.split())]


if __name__=='__main__':
    assert __debug__
    rows=grid()
    for i in (112,141,269,492):
        for n in (4,16,64):
            print(i,n,float(arc(rows,i,params(i),n)),flush=True)
