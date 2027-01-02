"""OpenAI Codex. Rotate an integrated sample and retain the sine kernel."""
from inverse_contact_dense import (
    Q,B,D,gap,cot,delta,EAST,S,distance,north,pair,exterior,
    region,finish,inside,base,INTERIOR,joint,transfer,
    SUPPORT,U,cap,A,H,T,allowed)

CAP=Q("1.974251")
TARGET=Q(".4527465")

def angle(x):
    assert 0<=x<1
    return x-x**3/3+x**5/5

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
    C=CAP+Q(SUPPORT[-1],D)*(level-U)
    assert level<C and s<1
    outer=(1-w)*(r*r+l*l*s*s)+2*abs(left-right)*r*l*s
    h=(1-l)*s
    middle=(C-level)*(h*h/2-h**4/24+h**6/720)
    middle+=Q(SUPPORT[-1],D)*(B-level)*W*h*h/4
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
    assert cap()<CAP
    p=joint(transfer(p))
    assert cover(p,TARGET)==(43,50,None)
    print('rotated eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
