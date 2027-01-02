"""OpenAI Codex. Curvature constrained by the perpendicular antipodal average."""
from inverse_contact_cap import R,D,mul,Q,upper,B
from inverse_contact_angles import gap,S,EAST,cache
from inverse_contact_chord import distance
from inverse_contact_north import LEVEL,north,exterior,pair,INTERIOR,region,finish,inside,base

N=240
SUPPORT=(955348,873916,48932,-84131,38409,848701,149218,-32445,107803,
    781202,252175,92506,181547,655762,355133,338035,161931,398774,404489,
    1322901,-12069,190352,723380,39476,-48238,-409367,537000,33515,16972,2003340)
U=Q('.48')
CAP=Q('2.044')

def cap():
    assert __debug__ and len(SUPPORT)==30 and all(type(i)is int for i in SUPPORT)
    rows=list(zip(*[iter(SUPPORT[1:-1])]*4,strict=True))
    rho=Q(SUPPORT[0],D)
    lam=Q(SUPPORT[-1],D)
    assert 0<lam<3
    radius=R**2
    cost=total=0
    for x,y,a,b in rows:
        norm=upper(Q(a*a+b*b,D*D))
        r2=Q(x*x+y*y,D*D)
        radius=max(radius,r2)
        total+=norm
        cost+=norm/(1-r2)-Q(a,D)
    assert 0<R<rho<1 and radius<rho**2
    powers=[(x,y)for x,y,a,b in rows]
    e=[]
    for k in range(2,N):
        z=0
        for i,(x,y,a,b) in enumerate(rows):
            powers[i]=mul(powers[i],(x,y))
            z+=mul(powers[i],(a,b))[0]
        c=(1-k-(lam*(-1)**(k//2)/(k+1) if k%2==0 else 0))*R**k
        e.append((c-Q(z,D**(k+1)))**2)
    t=radius/rho**2
    tail=(1+total/N)**2*t**N*(N*N/(1-t)+2*N*t/(1-t)**2+t*(1+t)/(1-t)**3)
    ss=tail+sum(u/rho**(2*k)for k,u in enumerate(e[1:],3))
    result=R*(1+cost+upper(e[0])+upper(((1-rho**2)**-2-1)*ss))+lam*(U-R)
    print('cross cap trillionths',result*10**12//1+1,flush=True)
    assert result<CAP<B
    return result

@cache
def cot(t,v):
    x=(1-3*t*t)-(3*t-t**3)*t*v
    y=(3*t-t**3)+(1-3*t*t)*t*v
    return x/y

def delta(x,y):
    assert 1+x*y>0
    return (x-y)/(1+x*y)

def check():
    a,b,d,e=Q('.375'),Q('.425'),Q('.96'),Q(1)
    r=max(abs(cot(a,d)),abs(cot(b,e)))+gap(b,d)
    print('displacement',float(r))
    assert r<Q('.175') and S+(B-S)*r*r/2<U
    cap()

def allowed(t,v):
    return Q('.375')<=t<=Q('.425') and Q('.96')<=v<=1

def cross(c,k,level):
    a,b,d,e=c
    x,y=k
    if not (allowed(a,d) and allowed(b,e) and allowed(x,y)):return 1
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    g=gap(x,y)
    z=cot(x,y)
    r=max(abs(delta(g,gap(a,e))),abs(delta(g,gap(b,d))))
    s=max(abs(delta(z,cot(a,d))),abs(delta(z,cot(b,e))))
    return ((1-w)*(B-level)*r*r+w*(CAP-level)*s*s)/2

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    count=extra=0
    while stack:
        c,i=stack.pop()
        a,b,d,e=c
        if (3-a*a)*a*a*d>1-3*a*a:continue
        if (B-level)**2>=(1+gap(b,d)**2)*(B-S)**2 or any(distance(c,k)<=h for k,h in prices.items()):
            count+=1
            continue
        if any(cross(c,k,level)<=p[k]-level for k in prices):
            extra+=1
            continue
        if i==depth:return count,extra,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,extra,None

TARGET=Q('.452727')

def east(p):
    assert __debug__ and LEVEL<TARGET<INTERIOR<S<B
    assert len(p)==28 and all(v<B for v in p.values())
    check()
    assert cover(p,TARGET)==(77,26,None)
    print('joint eastern contact comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
