"""OpenAI Codex. Paired curvature at nearly opposite rays."""
from inverse_slope_disks import Q,R,upper,mul
from inverse_contact import C,S

D=10**7
N=180
DATA=(9509917,14346976,8603262,0,-753115,0,8477318,1020597,-589700,531340,8028457,2107633,-94481,946370,7012381,3267412,747445,1044277,4889780,4163021,1779458,607131)
ARC=Q('.009')


def curvature(arc=ARC):
    assert __debug__
    rho,lam=[Q(v,D) for v in DATA[:2]]
    rows=[tuple(DATA[2:6])]
    assert rows[0][1]==rows[0][3]==0 and lam>=0
    for x,y,a,b in zip(DATA[6::4],DATA[7::4],DATA[8::4],DATA[9::4],strict=True):
        rows.extend([(x,y,a,b),(x,-y,a,-b)])
    assert len(rows)==9
    cost=0
    total=0
    r2=R*R
    for x,y,a,b in rows:
        t=Q(x*x+y*y,D*D)
        r2=max(r2,t)
        u=upper(Q(a*a+b*b,D*D))
        cost+=u/(1-t)-Q(a,D)
        total+=u
    assert 0<r2<rho*rho<1 and N*N>lam
    powers=[(x,y) for x,y,a,b in rows]
    res=[]
    for k in range(2,N):
        sx=sy=0
        for j,(x,y,a,b) in enumerate(rows):
            powers[j]=mul(powers[j],(x,y))
            u,v=mul(powers[j],(a,b))
            sx+=u
            sy+=v
        assert sy==0
        t=(-k*k+(lam if k%2==0 else 0))*R**k/(k+1)-Q(sx,D**(k+1))
        res.append((t*(min(1,k*arc) if k%2 else 1))**2)
    x=r2/rho**2
    tail=(1+total/N)**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
    ss=sum(g/rho**(2*k) for k,g in enumerate(res[1:],3))+tail
    budget=(1-rho**2)**-2-1
    q2=res[0]
    if q2*(budget-rho**4)>=rho**8*ss:
        err=upper(q2)+upper((budget-rho**4)*ss)
    else:
        err=upper(budget*(ss+q2/rho**4))
    return R*(cost+err)+lam*(R-S)


def check():
    bound=curvature()
    print('paired curvature',float(bound),flush=True)
    assert bound<Q('1.692')
    t,v=Q('.41683'),Q(39,40)
    assert (3-t*t)*t*t*v>1-3*t*t
    d=t*(1-v)/(1+t*t*v)
    assert d<ARC
    floor=S-Q('1.692')*d*d/2-C*d**3/3
    assert floor>Q('.45201775')
    print('contact floor',float(floor))
    arc=Q(".01")
    wide=curvature(arc)
    assert wide<Q("1.693") and S-Q('1.693')*arc**2/2-C*arc**3/3>Q(".452")
    print("wider curvature",float(wide))


if __name__=='__main__':
    check()
