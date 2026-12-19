"""OpenAI Codex. Exact chord distances under the support curvature bound."""
from inverse_contact_angles import weights,ends,twice,Q,S,EAST,cache
from inverse_contact_cap import B

@cache
def chord(u,v):
    return (u-v)**2/((1+u*u)*(1+v*v))

def maximum(x,a,b):
    return max(chord(x,a),chord(x,b))

def distance(c,s):
    a,b,d,e=c
    x,y=s
    u,v,w=weights(x,y)
    lo,hi,f,g=ends(*c)
    p,_,_,r=ends(x,x,y,y)
    base=u*maximum(twice(x),twice(a),twice(b))+w*maximum(r,f,g)
    flip=w*maximum(1/r,twice(a),twice(b))+u*maximum(1/twice(x),f,g)
    return v*maximum(p,lo,hi)+min(base,flip)

def passes(rect,p,level,depth=24):
    from inverse_contact import loss
    s=[(rect,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    count=0
    while s:
        c,i=s.pop()
        a,b,d,e=c
        if (3-a*a)*a*a*d>1-3*a*a:continue
        if S-loss(b,d)>=level or any(distance(c,k)<=h for k,h in prices.items()):
            count+=1
            continue
        if i==depth:return count,c
        x=(a+b)/2
        y=(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        s.extend((r,i+1)for r in parts)
    return count,None

LEVEL=Q('.4526465')

def verify():
    from inverse_contact_cap import cap,prices
    assert __debug__ and LEVEL<S<B and cap()<B
    p=prices()
    assert all(v<B for v in p.values())
    count,failed=passes(EAST,p,LEVEL,28)
    print('chord leaves',count,'failure',failed)
    assert count==64 and failed is None

if __name__=='__main__':
    verify()
