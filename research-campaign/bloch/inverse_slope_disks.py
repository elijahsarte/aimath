"""OpenAI Codex. Simultaneous complex derivative supports for the global projection slope."""
from inverse_slope import Q,upper,R

D=10**6
N=130
EIGHT=(932938,679635,122370,170299,141487,387794,264371,341260,59175,
       778264,-33870,8039,50280,808534,-207305,-6270,6813,91354,-416020,162758,
       -18523,467319,-515223,12182,-19718,678431,334410,15278,3998,705443,-399993,-5130,-5703)


THIRTEEN=(952587,683542,129418,160885,122054,349219,263694,359475,38206,
          785017,-15725,13154,45030,808401,-185961,-8159,8881,55682,-413711,166114,
          -12392,443284,-572037,12135,-12123,614790,313792,45801,9815,744743,
          -352266,-7392,-3407,126094,815136,250,-45,292657,-709921,3171,-1295,
          646591,-506731,-42,-4880,-730303,268580,376,16,-482220,-656931,286,94)


def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def verify(data,degree=1):
    assert degree in (0,1,2)
    assert __debug__ and all(type(x) is int for x in data) and len(data)%4==1
    rho=Q(data[0],D)
    rows=list(zip(data[1::4],data[2::4],data[3::4],data[4::4],strict=True))
    cost=0
    radius2=R*R
    total=1
    for x,y,a,b in rows:
        r2=Q(x*x+y*y,D*D)
        radius2=max(radius2,r2)
        norm=upper(Q(a*a+b*b,D*D))
        cost+=norm/(1-r2)-Q(a,D)
        total+=norm
    assert 0<R<rho<1 and radius2<rho*rho
    residuals=[]
    powers=[(x,y) for x,y,a,b in rows]
    for k in range(2,N):
        xsum=ysum=0
        for j,(x,y,a,b) in enumerate(rows):
            powers[j]=mul(powers[j],(x,y))
            X,Y=mul(powers[j],(a,b))
            xsum+=X
            ysum+=Y
        den=D**(k+1)
        if degree==0:
            residuals.append((-R**k/(k+1)-Q(xsum,den))**2+Q(ysum,den)**2)
        elif degree==1:
            residuals.append(Q(xsum,den)**2+(Q(k,k+1)*R**k-Q(ysum,den))**2)
        else:
            residuals.append((-Q(k*k,k+1)*R**k-Q(xsum,den))**2+Q(ysum,den)**2)
    x=radius2/rho**2
    if degree<=1:
        tail=total**2*x**N/(1-x)
    else:
        tail=(1+(total-1)/N)**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
    ss=sum(g/rho**(2*k) for k,g in enumerate(residuals[1:],3))+tail
    C=(1-rho**2)**-2-1
    assert C>rho**4
    q2=residuals[0]
    if q2*(C-rho**4)>=rho**8*ss:
        err=upper(q2)+upper((C-rho**4)*ss)
    else:
        err=upper(C*(ss+q2/rho**4))
    bound=R*(cost+err)
    print(len(rows),'disks, derivative',degree,'cap in trillionths',bound*10**12//1+1,flush=True)
    return bound


if __name__=='__main__':
    assert __debug__ and verify(EIGHT)<Q('.41681')
    assert verify(THIRTEEN)<Q('.40819')
