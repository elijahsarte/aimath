"""OpenAI Codex. An upper price on projection plus angular curvature."""
from inverse_slope_disks import Q,D,mul,upper,R
from inverse_contact_angles import check,EAST,prices

N=180
SUPPORT=(969842,852082,0,-98002,0,826800,125424,-73450,97028,826800,-125424,-73450,-97028,
    760081,254020,20734,124931,760081,-254020,20734,-124931,621104,369894,107161,90720,
    621104,-369894,107161,-90720,375470,414527,177300,26313,375470,-414527,177300,-26313,
    84204,585175,9154,-934,84204,-585175,9154,934)
B=Q('2.17184')

def cap():
    data=SUPPORT
    assert __debug__ and len(data)==45 and all(type(x) is int for x in data)
    rho=Q(data[0],D)
    rows=list(zip(data[1::4],data[2::4],data[3::4],data[4::4],strict=True))
    cost=0
    radius2=R*R
    total=0
    for x,y,a,b in rows:
        r2=Q(x*x+y*y,D*D)
        radius2=max(radius2,r2)
        norm=upper(Q(a*a+b*b,D*D))
        cost+=norm/(1-r2)-Q(a,D)
        total+=norm
    assert 0<R<rho<1 and radius2<rho*rho
    powers=[(x,y) for x,y,a,b in rows]
    residuals=[]
    for k in range(2,N):
        xsum=ysum=0
        for j,(x,y,a,b) in enumerate(rows):
            powers[j]=mul(powers[j],(x,y))
            X,Y=mul(powers[j],(a,b))
            xsum+=X
            ysum+=Y
        den=D**(k+1)
        residuals.append(((1-k)*R**k-Q(xsum,den))**2+Q(ysum,den)**2)
    x=radius2/rho**2
    tail=(1+total/N)**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
    ss=sum(g/rho**(2*k) for k,g in enumerate(residuals[1:],3))+tail
    C=(1-rho*rho)**-2-1
    assert C>rho**4
    q2=residuals[0]
    if q2*(C-rho**4)>=rho**8*ss:
        err=upper(q2)+upper((C-rho**4)*ss)
    else:
        err=upper(C*(ss+q2/rho**4))
    result=R*(1+cost+err)
    print('curvature cap trillionths',result*10**12//1+1,flush=True)
    assert result<B
    return result

LEVEL=Q('.452646')

def verify():
    from inverse_contact_angles import S,contact
    from inverse_clip_sharp import TARGET,exterior
    assert __debug__ and TARGET==S and LEVEL<S<B and cap()<B
    panels=exterior()
    a,b,d,e=EAST
    rest=[v for (x,y,u,z),v in panels.items() if not (a<=x<y<=b and d<=u<z<=e)]
    assert len(rest)==17 and min(rest)>LEVEL
    p=prices()
    assert all(v<B and 2*contact(EAST,k)<1 for k,v in p.items())
    n,failed,v=check(EAST,p,LEVEL,22,cap=B-LEVEL)
    print('adjusted contact check',n,failed,v*10**12//1,flush=True)
    assert n==46 and failed is None and v>LEVEL

if __name__=='__main__':
    verify()
