"""Exactly rounded sector lower sum for the dihedral Green matrix."""
from math import isqrt
from fractions import Fraction as Q
from adaptive import AG

M=10**8
k,K=509807621,509807622
poles=((121494066,56385592),(254903810,118301270))

def check_poles():
    assert (2*k-5*M)**2 < 27*M*M < (2*K-5*M)**2
    lo,hi=Q(k,M),Q(K,M)
    D,H=1+lo+lo**2,1+hi+hi**2
    for (x,y),(u,U,v,V) in zip(poles,[
        (3*lo**2/(2*H),3*hi**2/(2*D),lo*(2+lo)/(2*H),hi*(2+hi)/(2*D)),
        (lo/2,hi/2,(lo+2)/6,(hi+2)/6)]):
        assert x-2<M*u<=M*U<x+2 and y-2<M*v<=M*V<y+2

def lower(N):
    assert __debug__ and N>0 and M%(4*N)==0
    check_poles()
    step=M//N
    total=count=0
    for i in range(N):
        X=(i+1)*step
        for j in range(i):
            Y=j*step
            if M*(X*X+3*Y*Y)<K*(2*X-M)*M: continue
            x,y=X-step//2,Y+step//2
            a=b=c=err2=0
            for _ in range(3):
                for s in (1,-1):
                    u=v=0
                    e=8
                    for sign,(p,q) in zip((1,-1),poles):
                        dx,dy=x+p,y-s*q
                        r2=dx*dx+3*dy*dy
                        r=isqrt(r2)
                        delta=step+4
                        assert r>delta
                        e+=1+M*M*delta//(r*(r-delta))
                        u+=sign*(M*M*dx//r2)
                        v-=sign*(M*M*dy//r2)
                    h=(-u-3*s*v)//2
                    l=(s*u-v)//2
                    a+=h*h
                    b+=h*l
                    c+=3*l*l
                    err2+=e*e
                x,y=(-x-3*y)//2,(x-y)//2
            eig=(a+c-isqrt((a-c)**2+12*b*b)-1)//2
            total+=max(0,isqrt(max(0,eig))-isqrt(err2)-1)**2
            count+=1
    assert 173205**2<3*10**10
    return count,Q(3*173205*total,314160*M*M*N*N)

if __name__=='__main__':
    n,loss=lower(1000)
    t=Q('.00046417')
    gain=Q('.002022')*t-(Q('1.05306196')-loss+Q(9,8))*t*t
    print(n,float(loss),float(AG/(1+gain)))
    assert n==161331
    assert loss>Q('.05128970')
    assert AG/(1+gain)<Q('.471861426804')
