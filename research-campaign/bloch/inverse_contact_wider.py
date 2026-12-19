"""OpenAI Codex. Extend the middle arc by the arctangent bound."""
from inverse_contact_integral import (Q,B,cap,CAP,SUPPORT,D,U,gap,cot,delta,
    EAST,S,distance,north,pair,exterior,region,finish,inside,base,INTERIOR)
from inverse_contact_transfer import transfer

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

TARGET=Q('.452743')

def east(p):
    assert __debug__ and TARGET<INTERIOR<S<B
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    cap()
    p=transfer(p)
    assert cover(p,TARGET)==(41,14,None)
    print('extended eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
