"""OpenAI Codex. Use the slope difference on the perpendicular rays."""
from inverse_contact_rotate import (
    Q,B,gap,cot,delta,EAST,S,distance,north,pair,exterior,
    region,finish,inside,base,INTERIOR,joint,transfer,A,H,T,allowed,angle)
from inverse_contact_cap import mul,upper,R
from inverse_contact_dense import U
from inverse_contact_rotate import TARGET as FLOOR, east as previous

D=10**9
N=360
SUPPORT=(980000000, 883801804, 93660718, -31191205, 35383743, 860955490, 158457946, -10633466, 60341541, 756162708, 294705886, 113632461, 106311641, 646465459, 359584756, 325394601, 111490414, 423986414, 395428759, 1484410578, -64591811, 322651812, 669625387, 60766762, -38663440, 215716009, 781053528, 8556495, -17729888, 894239086, 30964369, -39711201, 11608672, -106839923, 862567349, -3476717, 556678, 109304377, 840111829, -1544625, -8176951, 2065482, 865608931, -3726245, -2841966, -426213450, 621370338, 9261955, 7525361, -478803970, 405720036, 36247487, 6603737, -764728460, 246501662, 614579, -461654, -329034610, 754235276, 1196513, 5333025, 524756388, 744287962, 277007, 61262, 702400583, 589641097, 244876, -128621, -218139707, 828689281, -1988128, 3085430, 821237586, 225907639, 30622622, 85394251, 3061064848)
MU=Q(144270050,D)
LAM=Q(SUPPORT[-1],D)
J=Q('3.714')
K=B-FLOOR
CAP=Q('1.967790')
TARGET=Q('.4527467')

def lower_curvature():
    rho=Q('.83')
    t=R**2/rho**2
    ss=sum(t**k*Q(k*k,k+1)**2 for k in range(2,N))
    ss+=t**N*(N*N/(1-t)+2*N*t/(1-t)**2+t*(1+t)/(1-t)**3)
    assert R==Q('.59') and R*upper(ss*((1-rho**2)**-2-1))+Q('.253')<J

def cap():
    assert __debug__ and len(SUPPORT)==78 and all(type(i)is int for i in SUPPORT)
    rows=list(zip(*[iter(SUPPORT[1:-1])]*4,strict=True))
    rho=Q(SUPPORT[0],D)
    lam=Q(SUPPORT[-1],D)
    assert 0<lam<4 and 0<MU<Q(1,2) and N==360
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
        c+=MU*(1-k*(0,1,0,-1)[k%4])*R**k/(k+1)
        e.append((c-Q(z,D**(k+1)))**2)
    t=radius/rho**2
    tail=(1+total/N)**2*t**N*(N*N/(1-t)+2*N*t/(1-t)**2+t*(1+t)/(1-t)**3)
    ss=tail+sum(u/rho**(2*k)for k,u in enumerate(e[1:],3))
    result=R*(1+cost+upper(e[0])+upper(((1-rho**2)**-2-1)*ss))+lam*(U-R)+MU*(R-Q(".39"))
    print('cross cap trillionths',result*10**12//1+1,flush=True)
    assert result<CAP<B
    return result

def cross(c,k,level):
    a,b,d,e=c
    x,y=k
    if not (allowed(a,d) and allowed(b,e) and allowed(x,y)):return 1
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
    right=1-w-left
    g=gap(x,y)
    z=cot(x,y)
    r=angle(max(abs(delta(g,gap(a,e))),abs(delta(g,gap(b,d)))))
    s=angle(max(abs(delta(z,cot(a,d))),abs(delta(z,cot(b,e)))))
    l=Q(7,8)*w
    assert min(w,left,right)>=0 and 0<=l<1 and r+l*s<1
    start=angle(max(abs(cot(a,d)),abs(cot(b,e))))
    stop=(1-l)*angle(abs(z))+l*start
    W=gap(b,d)**2+start**2/2+start*stop/3+stop**2/6
    C=CAP+LAM*(level-U)-MU*(FLOOR-Q(".39"))
    C+=MU*K*gap(b,d)+(K+J)*MU**2/(4*LAM)
    assert level<C and s<1
    outer=(1-w)*(r*r+l*l*s*s)+2*abs(left-right)*r*l*s
    h=(1-l)*s
    middle=(C-level)*(h*h/2-h**4/24+h**6/720)
    middle+=LAM*K*W*h*h/4
    return (B-level)*outer/2+w*middle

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

def east(p):
    assert __debug__ and TARGET<INTERIOR<S<B
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    assert FLOOR<TARGET and cap()<CAP
    lower_curvature()
    p=joint(transfer(p))
    assert cover(p,TARGET)==(43,114,None)
    print('slope eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    p=north(pair(exterior()))
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
