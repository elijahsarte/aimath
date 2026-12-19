"""OpenAI Codex. Eliminate minimizing triples by exact angular distances."""
from fractions import Fraction as Q
from functools import cache

K=Q('2.022')
S=Q('.45275855')

@cache
def weights(x,y):
    assert 0<=x<=Q(3,5) and 0<=y<=1
    t=x*x
    a=Q(1,2)-(1-y)*(1-t)/(4*(1+t*y))
    b=(1+t)*(1-y)/(4*(1-t*y))
    c=Q(1,2)-t*(1-y*y)/(2*(1-t*t*y*y))
    assert a+b+c==1 and min(a,b,c)>=0
    return a*b,a*c,b*c

def gap(x,y):
    return x*(1-y)/(1+x*x*y)

def span(x,y):
    return x*(1+y)/(1-x*x*y)

@cache
def dist(u,v):
    return ((u-v)/(1+u*v))**2

@cache
def ends(a,b,d,e):
    return gap(a,e),gap(b,d),span(a,d),span(b,e)

@cache
def twice(t):
    return 2*t/(1-t*t)

def contact(c,s):
    a,b,d,e=c
    x,y=s
    u,v,w=weights(x,y)
    lo,hi,f,g=ends(*c)
    p,q,_,r=ends(x,x,y,y)
    assert p==q
    base=4*u*max(dist(x,a),dist(x,b))+w*max(dist(r,f),dist(r,g))
    flip=w*max(dist(1/r,twice(a)),dist(1/r,twice(b)))+u*max(dist(1/twice(x),f),dist(1/twice(x),g))
    return v*max(dist(p,lo),dist(p,hi))+min(base,flip)

def lower(c,prices,cap=K):
    from inverse_contact import loss
    return max(S-loss(c[1],c[2]),max(v-2*cap*contact(c,k) for k,v in prices.items()))

def check(c,prices,level,n=16,*,cap=K):
    a,b,d,e=c
    assert 0<a<b<=Q(3,5) and 0<=d<e<=1
    stack=[(c,0)]
    leaves=0
    result=1
    while stack:
        rect,i=stack.pop()
        x,y,u,v=rect
        if (3-x*x)*x*x*u>1-3*x*x:
            continue
        val=lower(rect,prices,cap)
        if val>=level:
            leaves+=1
            result=min(val,result)
            continue
        if i>=n:
            return leaves,rect,val
        x,y,u,v=rect
        r=(x+y)/2
        z=(u+v)/2
        parts=[(x,r,u,v),(r,y,u,v)] if i%2 else [(x,y,u,z),(x,y,z,v)]
        stack.extend((p,i+1)for p in parts)
    return leaves,None,result

EAST=Q(3,10),Q(17,40),Q(9,10),Q(1)
LEVEL=Q('.45264')

def prices():
    from inverse_clip_blend import NEW,FILE,FOCUS,json,point
    p={}
    for f in (FOCUS,NEW,FILE):
        for h,row in json.loads(f.read_text()):
            k=tuple(map(Q,row[0]))
            if k[0]<EAST[0]:
                continue
            assert EAST[0]<=k[0]<=EAST[1] and EAST[2]<=k[1]<=EAST[3]
            p[k]=max(p.get(k,Q(0)),point(row,S,Q(h)))
    assert len(p)==21
    return {k:Q(v*10**12//1,10**12) for k,v in p.items()}

def excluded():
    from inverse_clip_sharp import TARGET,exterior
    from inverse_projection import P0
    from inverse_contact import M,C
    assert __debug__ and TARGET==S and C>2*P0 and K==M+C
    panels=exterior()
    a,b,d,e=EAST
    rest=[v for (x,y,u,z),v in panels.items() if not (a<=x<y<=b and d<=u<z<=e)]
    assert len(rest)==17 and min(rest)>LEVEL
    count,failed,val=check(EAST,prices(),LEVEL,22)
    print('contact leaves',count,'failed',failed,'floor in trillionths',val*10**12//1,flush=True)
    assert failed is None and val>LEVEL and count==49

if __name__=='__main__':
    excluded()
