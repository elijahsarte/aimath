"""Real and imaginary parts of selected horizontal strip integrals."""
from strip_certs import B,S,n,C,N,k,Q,step,ctr,zero,raw_tile,one,sqrt
def strip(path,L=14):
    T=zero,0,0
    for i in path:T=step(T,i)
    result=raw_tile(T[0],*reversed(ctr(T)),T[2])
    tail=Q(0)
    for a in (0,1):
        V=T
        for l in range(L):
            V=step(V,ctr(V)[a])
            result+=raw_tile(V[0],*reversed(ctr(V)),V[2])
        w=V[0]*n[ctr(V)[a]].cc()
        if a==1:w=w.cc()
        center=B(-73*S//100,39*S//100)
        assert (w-center).upper<S//20
        assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper<S//40
        assert 2*(k.hi()-1)<(C.lo()+Q('.68'))**2
        tail+=Q(200)*(1-(w*w.cc()).lo())**2
    error=tail+(2*L+1)*Q(660)*Q(50,69)**N/(1-Q(50,69))
    im=result.imag()
    re=result*sqrt(Q(3))
    assert im.hi()<0
    low=-im.hi()/Q('6.28320')-error
    real=min(re.lo()/Q('6.28318'),re.lo()/Q('6.28320'))-error
    print(path,float(low),float(real),flush=True)
    return low,real
if __name__=='__main__':
    from tensor_price import floors
    assert __debug__
    for path,i,r in floors.values():
        a,b=strip(list(map(int,path)))
        assert a>Q(i,10**9) and b>Q(r,10**9)
