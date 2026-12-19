"""OpenAI Codex. Integrate a variable curvature cap along the middle arc."""
from inverse_contact_cap import R,D,mul,Q,upper,B
from inverse_contact_angles import gap,S,EAST,cache
from inverse_contact_chord import distance
from inverse_contact_north import LEVEL,north,exterior,pair,INTERIOR,region,finish,inside,base

from inverse_contact_crosscap import cot,delta,allowed

N=240
SUPPORT=(962242,876286,82248,-52917,46793,850069,165551,-17207,90149,782504,255293,84603,167563,655764,349744,352186,176716,408587,402936,1280181,18343,231376,707107,48312,-44201,-22034,823035,-8102,-9291,885115,16151,-35062,5768,-415485,503052,36456,15376,2104034)
U=Q(477,1000)
CAP=Q(2022,1000)

def cap():
    assert __debug__ and len(SUPPORT)==38 and all(type(i)is int for i in SUPPORT)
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

def cross(c,k,level):
    a,b,d,e=c
    x,y=k
    if not (allowed(a,d) and allowed(b,e) and allowed(x,y)):return 1
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    g=gap(x,y)
    z=cot(x,y)
    r=max(abs(delta(g,gap(a,e))),abs(delta(g,gap(b,d))))
    s=max(abs(delta(z,cot(a,d))),abs(delta(z,cot(b,e))))
    start=max(abs(cot(a,d)),abs(cot(b,e)))
    stop=abs(z)
    W=gap(b,d)**2+start**2/2+start*stop/3+stop**2/6
    effective=CAP+Q(SUPPORT[-1],D)*(level+(B-level)*W/2-U)
    return ((1-w)*(B-level)*r*r+w*(effective-level)*s*s)/2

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

TARGET=Q('.452728')

def east(p):
    assert __debug__ and LEVEL<TARGET<INTERIOR<S<B
    assert len(p)==28 and all(v<B for v in p.values())
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    cap()
    assert cover(p,TARGET)==(61,27,None)
    print('integrated eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
