"""OpenAI Codex. Nineteen conjugate supports for the middle arc."""
from inverse_contact_integral import (Q,B,D,gap,cot,delta,
    EAST,S,distance,north,pair,exterior,region,finish,inside,base,INTERIOR)
from inverse_contact_joint import joint,transfer
from inverse_contact_cap import mul,upper,R

N=240
SUPPORT=(982000, 878179, 104295, -34665, 47449, 855086, 175189, -3954, 66580, 752480, 302497, 110656, 94744, 644753, 361172, 325191, 112992, 408717, 387303, 1741545, -71818, 296743, 675547, 66318, -42045, 182163, 787063, 8787, -18631, 891295, 34501, -46675, 15257, -149166, 855730, -3511, 568, 71065, 842209, -1655, -8448, -38739, 862272, -3955, -2985, -457156, 603677, 8381, 7447, -500069, 390412, 32029, 7376, -798642, 238785, 323, -221, -364040, 737576, 944, 5444, 501044, 752441, 420, 89, 691237, 583400, 507, -219, -258335, 816164, -2093, 3080, 818324, 244984, 34159, 64546, 3132790)
U=Q(".47")
CAP=Q("1.975")

def cap():
    assert __debug__ and len(SUPPORT)==78 and all(type(i)is int for i in SUPPORT)
    rows=list(zip(*[iter(SUPPORT[1:-1])]*4,strict=True))
    rho=Q(SUPPORT[0],D)
    lam=Q(SUPPORT[-1],D)
    assert 0<lam<4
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

A,H,T=Q('.335'),Q('.425'),Q('.935')

def allowed(t,v):
    return A<=t<=H and T<=v<=1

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
    assert s<1 and r<1
    s=s-s**3/3+s**5/5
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

TARGET=Q('.4527462')

def east(p):
    assert __debug__ and TARGET<INTERIOR<S<B
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    cap()
    p=joint(transfer(p))
    assert cover(p,TARGET)==(44,45,None)
    print('dense eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
