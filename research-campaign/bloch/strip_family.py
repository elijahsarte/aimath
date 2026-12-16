"""Seven disjoint strip pairs and exact first-variation intervals."""
from strip_certs import B,S,n,C,N,k,Q,step,ctr,zero,tile,one
def strip(path,L=14):
    T=zero,0,0
    for i in path:T=step(T,i)
    result=tile(T[0],*reversed(ctr(T)),T[2])
    tail=Q(0)
    for a in (0,1):
        V=T
        for l in range(L):
            V=step(V,ctr(V)[a])
            result+=tile(V[0],*reversed(ctr(V)),V[2])
        w=V[0]*n[ctr(V)[a]].cc()
        if a==1:w=w.cc()
        center=B(-73*S//100,39*S//100)
        assert (w-center).upper<S//20
        assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper<S//40
        assert 2*(k.hi()-1)<(C.lo()+Q('.68'))**2
        tail+=Q(200)*(1-(w*w.cc()).lo())**2
    error=tail+(2*L+1)*Q(660)*Q(50,69)**N/(1-Q(50,69))
    assert result.hi()<0
    low=-result.hi()/Q('6.28320')-error
    high=-result.lo()/Q('6.28318')+error
    print(path,float(low),float(high),flush=True)
    return low,high

if __name__=='__main__':
    from shells import geometry,AG,remainder,product
    assert __debug__
    prev=Q(1)
    val=0
    floors=[318075,139144,50654,39851,21318,9030,8245]
    for path in ('12','202','0101','021','1020','1201','2120'):
        a,b=strip(list(map(int,path)))
        assert Q(floors.pop(0),10**9)<a<=b<prev
        prev=a
        val+=a
    print(float(val))
    assert val>Q('.000586')
    t=Q('.000826')
    v,u,shape=Q('1.5012'),Q('3.00001'),Q('1.125002')
    print(geometry(t,u,shape))
    for s in product(range(-1,2),repeat=3):
        active=sum(x!=0 for x in s)
        if active<3:remainder(s,t,Q(1) if active<2 else v)
    err=Q('1.05306196')-Q('.05128970')+v-Q('1.500603218')+u-Q('3.000000728')
    gain=6*Q('.000586')*t-(err+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert AG/(1+gain)<Q('.471860967955')
