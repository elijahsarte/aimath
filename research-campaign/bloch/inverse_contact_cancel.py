"""OpenAI Codex. Global curvature by conjugate supports and cancellation in the signed slope integral."""
from inverse_contact_slope import (
    Q,gap,cot,delta,EAST,S,distance,north,pair,exterior,
    region,finish,inside,base,INTERIOR,joint,transfer,A,H,T,allowed,angle,
    mul,upper,R,U,FLOOR,LAM,MU,CAP,previous,cap,D,N)

GDATA=(847081105, 119009471, -86158708, 93753371, 816346318, 201076386, -25878002, 123924161, 670676665, 361064804, 117970240, 124341547, 547830952, 427165056, 146839434, 68702227, 184803630, 341762964, 288577559, 13069763, -108472281, 441922581, 1934, 365, -169570824, 582936710, 785, 121, 863200126, 39329210, -112464364, 31937884, -27075645, 758744005, -56, -259, 575352290, 749316273, -204, 15, 402056850, 474911809, 45578, 10614, -325758064, 669301094, -710, -863, -458782502, 410132746, -936, 135, -457409612, -49791800, 104948, 6696, -460539585, 580323978, -651, -3831, 165638010, 542192341, 18779, -3065, 379305575, 428054203, 226854293, 42668553, -237641152, 742651744, 555, 27, 759429170, 282275323, 43320843, 142490661)
B=Q("2.1311")
K=B-FLOOR
J=Q(".79")
TARGET=Q(".4527469")


def third_derivative():
    rho=Q(".87")
    t=(R/rho)**2
    ratio=t*(1+Q(1,N))**4
    assert ratio<1 and R==Q(".59")
    ss=sum(t**k*Q(k**3,k+1)**2 for k in range(2,N))
    ss+=t**N*N**4/(1-ratio)
    V=Q(19)
    assert R*upper(ss*((1-rho**2)**-2-1))+Q(".253")<V
    h=V*MU/LAM
    assert K>h>0 and 2*h/3+h*h/(4*K)<J


def global_cap():
    assert __debug__ and len(GDATA)==76 and all(type(i)is int for i in GDATA)
    rows=list(zip(*[iter(GDATA)]*4,strict=True))
    rho=Q(".982")
    assert N==360 and D==10**9
    radius=R**2
    cost=total=0
    for x,y,a,b in rows:
        norm=upper(Q(a*a+b*b,D*D))
        r2=Q(x*x+y*y,D*D)
        radius=max(radius,r2)
        t=r2/rho**2
        total+=norm**2*t**N/(1-t)
        cost+=norm/(1-r2)-Q(a,D)
    assert 0<R<rho<1 and radius<rho**2
    powers=[(x,y)for x,y,a,b in rows]
    e=[]
    for k in range(2,N):
        z=0
        for i,(x,y,a,b) in enumerate(rows):
            powers[i]=mul(powers[i],(x,y))
            z+=mul(powers[i],(a,b))[0]
        c=(1-k)*R**k
        e.append((c-Q(z,D**(k+1)))**2)
    t=R**2/rho**2
    tail=20*(total+t**N*(N*N/(1-t)+2*N*t/(1-t)**2+t*(1+t)/(1-t)**3))
    ss=tail+sum(u/rho**(2*k)for k,u in enumerate(e[1:],3))
    result=R*(1+cost+upper(e[0])+upper(((1-rho**2)**-2-1)*ss))
    print('global cap trillionths',result*10**12//1+1,flush=True)
    assert result<B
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
    assert CAP+LAM*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    assert FLOOR<TARGET and cap()<CAP
    third_derivative()
    global_cap()
    p=joint(transfer(p))
    assert cover(p,TARGET)==(43,55,None)
    print('cancellation eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    p=north(pair(exterior()))
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
