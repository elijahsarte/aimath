"""OpenAI Codex. Tighter signed gain using the positive log mass."""
from strip_certs import B,S,n,C,N,k,Q,step,ctr,zero,raw_tile,one,sqrt
from positive_chart import vertex
from kink_basis import pi_lo,pi_hi
from local_price import L,U,R,paths
from kink_reprice import W

a=Q('.65')
mass=(1-a*a)*vertex/(a-vertex)
tail_bound=mass**2*(N+2)**2/(4*2**N)
assert tail_bound<Q(1,10**24) and (N+3)**2<2*(N+2)**2

def precise_intervals(path, depth=14):
    T=zero,0,0
    for i in path:T=step(T,int(i))
    total=raw_tile(T[0],*reversed(ctr(T)),T[2])
    tail=Q(0)
    for side in (0,1):
        V=T
        for _ in range(depth):
            V=step(V,ctr(V)[side])
            total+=raw_tile(V[0],*reversed(ctr(V)),V[2])
        w=V[0]*n[ctr(V)[side]].cc()
        if side==1:w=w.cc()
        center=B(-73*S//100,39*S//100)
        assert (w-center).upper<S//20
        assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper<S//40
        assert 2*(k.hi()-1)<(C.lo()+Q('.68'))**2
        tail+=Q(200)*(1-(w*w.cc()).lo())**2
    error=tail+(2*depth+1)*tail_bound
    im=total.imag()
    re=total*sqrt(Q(3))
    assert im.hi()<0 and re.hi()<0
    return ((-im.hi()/(2*pi_hi)-error, -im.lo()/(2*pi_lo)+error),
            (re.lo()/(2*pi_lo)-error, re.hi()/(2*pi_hi)+error))


def precision(path, depth=14):
    imaginary, real = precise_intervals(path, depth)
    return imaginary[0], real[0]

def improved():
    change=Q(0)
    for i in range(1,7):
        v=Q(W[i],10**6)
        w=1-R*v*v
        h=((1-v*v)/w-w)/2
        assert v>0 and w>0 and h>0
        l,u=precision(paths[i-1])
        assert l>Q(L[i],10**9) and u>Q(U[i],10**9)
        change+=6*(v/w*(l-Q(L[i],10**9))+h*(u-Q(U[i],10**9)))
    return change

if __name__=='__main__':
    assert __debug__
    delta=improved()
    print(float(tail_bound),float(delta),flush=True)
    assert delta>Q('.000000000227436')
