"""OpenAI Codex. Integrate squared angle across the sign change."""
from inverse_contact_perp import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous)
from inverse_contact_cancel import delta,CAP,LAM,U,MU,FLOOR,K,J
from inverse_contact_perp import V,W as FOURTH,parameters,U2

def signed_angle(x):
    if x >= 0:
        return x-x**3/3,angle(x)
    return -angle(-x),x-x**3/3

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
    def charge(start,sample):
        stop=(1-l)*sample+l*start
        return start**2/2+start*stop/3+stop**2/6
    ends=(signed_angle(cot(b,e))[0],signed_angle(cot(a,d))[1])
    assert ends[0]<=ends[1]
    W=gap(b,d)**2+max(charge(i,j) for i in ends for j in signed_angle(z))
    C=CAP+LAM*(level-U)-MU*(FLOOR-Q(".39"))
    G=gap(b,d)
    gamma=MU/LAM
    allowance=K+J
    if G>0:
        defect=max(0,2*K-4*(S-level)/G**2+V*G/3)
        allowance=min(allowance,defect+4*V*gamma/3)
    C+=MU*K*G+allowance*MU**2/(4*LAM)
    assert level<C and s<1
    outer=(1-w)*(r*r+l*l*s*s)+2*abs(left-right)*r*l*s
    h=(1-l)*s
    middle=(C-level)*(h*h/2-h**4/24+h**6/720)
    middle+=LAM*K*W*h*h/4
    lo=signed_angle(gap(a,e))[0]
    dx=max(0,signed_angle(g)[0]-G,lo-signed_angle(g)[1])
    lower=max(0,dx-l*s)
    alpha=max(map(abs,ends))
    assert 0<=lo<=G
    bound=K
    for lam,mu,xi,limit,_ in parameters():
        value=limit-S+mu*(level+K*alpha**2/2-U2)+(mu-xi)*V*G**2/2
        value+=V*max(abs(lo-xi),abs(G-xi))+FOURTH*G**2/2
        bound=min(bound,value)
    assert bound>0
    gain=min(left,right)*lower**2*max(0,K-bound-V*(r+l*s)/3)
    return K*outer/2+w*middle-gain

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    count=extra=outer=0
    while stack:
        c,i=stack.pop()
        a,b,d,e=c
        if (3-a*a)*a*a*d>1-3*a*a:continue
        if (B-level)**2>=(1+gap(b,d)**2)*(B-S)**2 or any(distance(c,k)<=h for k,h in prices.items()):
            count+=1
            continue
        if midpoint(c,level):
            outer+=1
            continue
        if any(cross(c,k,level)<=p[k]-level for k in prices):
            extra+=1
            continue
        if i==depth:return count,outer,extra,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,None



TARGET=Q(".4527471")

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    assert all(0<lam<1 and mu>xi>=0 for lam,mu,xi,_,_ in parameters())
    assert cover(joint(transfer(p)),TARGET,46)==(41,3,45,None)
    print('conditional eastern comparison',TARGET,flush=True)


if __name__=='__main__':
    from inverse_contact_cancel import previous as rotated, east as cancelled
    p=north(pair(exterior()))
    rotated(p)
    cancelled(p)
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
