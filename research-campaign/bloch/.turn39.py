"""OpenAI Codex. Signed rotations in the integral mean test."""
from inverse_contact_mean import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous,
    V,FOURTH,U2,FLOOR,K,signed_angle,cross,delta,integrated,DATA,support)
from inverse_contact_perp import parameters

def turn(c,k,middle,level):
    a,b,d,e=c
    x,y=k
    assert allowed(x,y) and cot(x,y)==0
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
    right=1-w-left
    l=Q(7,8)*w
    assert min(w,left,right)>=0 and l<1
    g=gap(x,y)
    ds=(signed_angle(delta(g,gap(b,d)))[0],signed_angle(delta(g,gap(a,e)))[1])
    ends=signed_angle(cot(b,e))[0],signed_angle(cot(a,d))[1]
    assert 0<ends[0]<=ends[1] and ds[0]<=ds[1]
    alpha=ends[1]
    shift=l*alpha
    h=shift+max(map(abs,ds))
    def squares(t,s):
        return left*(t+l*s)**2+right*(t-l*s)**2
    outer=max(squares(t,s)for t in ds for s in ends)
    lo=signed_angle(gap(a,e))[0]
    G=gap(b,d)
    assert G>0 and 0<=lo<=G
    slope=V*G**2/6-2*(S-level)/G
    bound=K
    for lam,mu,xi,limit,_ in parameters():
        value=limit-S+mu*(level+middle-U2)+(mu-xi)*slope
        value+=V*max(abs(lo-xi),abs(G-xi))+FOURTH*G**2/2
        bound=min(bound,value)
    p=max(0,ds[0]+l*ends[0],-ds[1]-shift)
    q=max(0,ds[0]-shift,-ds[1]+l*ends[0])
    gain=min(left*p*p,right*q*q)*max(0,K-bound-V*h/3)
    charge=(1-l)**2*(middle+V*l*alpha**3/6)
    return K*outer/2-gain+w*charge

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    centers=[k for k in prices if allowed(*k) and cot(*k)==0]
    count=extra=outer=special=0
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
        m=integrated(c,level)
        if m is not None and any(turn(c,k,m,level)<=p[k]-level for k in centers):
            special+=1
            continue
        if i==depth:return count,outer,extra,special,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,special,None



