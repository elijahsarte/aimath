"""OpenAI Codex. Cross-check normal directions, centered energies and rescaling."""
from gap_disks import (geometry, labels, edges, key, axes, shifted, hessian, Q,
                       n, zero, W, tensor, rt, square)
from side_kinks import norm, projection, modes
from metric_price import integrals, SCALE, rho
from disk_credit import credit

def checks():
    for i in range(1,8):
        geometry({k for k in range(3) if (i>>k)&1})
    rec={}
    labels(rec)
    num=0
    for p,q,w,u,l in edges():
        for j in range(3):
            for sign in (-1,1):
                a,b=(key(tuple((j+sign*i)%3 for i in word))[0] for word in (w,u))
                for x,y in ((a,b),(b,a)):
                    if x not in rec:continue
                    rot,_,(z,s,o)=rec[x][0]
                    orient=1-2*o
                    normal={tuple(orient*v for v in axes[(s+rot+orient*i)%3])
                            for i in range(3)}
                    assert (y[0]-x[0],y[1]-x[1]) in normal
                    num+=1
    assert num==714
    for recs in list(rec.values())[:3]:
        j,_,(z,s,o)=recs[0]
        h=shifted(z,zero,Q(0))
        for a,b in zip(h,hessian(z,12)):
            assert a.lo()<=b.lo()<=b.hi()<=a.hi()
        pat=tuple(next((v for k,v,_ in recs if i==k),0) for i in range(3))
        x,y=tensor(W,pat)
        c=-n[(s+j)%3]*(h[0].cc() if o else h[0])
        r=Q(1,2)
        v=square(x*c-y*c.imag()*rt/3)*r**4/16
        v+=(square(x)+square(y))*sum(max(Q(0),(h[k]*h[k].cc()).lo())*r**(2*k+4)/
                   (16*(k+1)**2*(k+2)) for k in range(1,len(h)))
        assert v<=credit(W,recs,len(h))<=v+Q(1,10**45)
    r=Q('.144')
    checks=0
    for m,e in modes:
        k=(m,e,0)
        for side in (0,1):
            p=side+1
            t=p,side,0
            if k==t:continue
            a=integrals({k:SCALE,t:SCALE})[0]+integrals({k:SCALE*(-1)**(m+e),t:SCALE})[0]
            base=norm(r,m)/r**(2*m+2)+norm(r,p)/r**(2*p+2)
            row=projection(r,side)[1]
            v=row.get((m,e),zero)
            b=2*norm(r,m)/r**(2+m+p)
            assert a.lo()*(r/rho)**2<=base+b*v.hi()
            assert a.hi()*(r/rho)**2>=base+b*v.lo()
            checks+=1
    print(num,checks)

if __name__=='__main__':
    assert __debug__
    checks()
