"""OpenAI Codex. Count completions of the signed isolated-vertex partition."""
from isolated_corner import both,rowgroups,subgraphs,Counter,pairs,lru_cache
from math import comb,factorial,prod
from fractions import Fraction

@lru_cache(None)
def ways(h,d):
    if not h:return ((d,1),)
    out=Counter()
    for a,n in Counter(d).items():
        if a==0:continue
        # Recurse on all larger degree classes, so each subset occurs once.
        rest=tuple(v for v in d if v>a)
        low=tuple(v for v in d if v<a)
        for k in range(1,min(n,h)+1):
            for tail,c in ways(h-k,rest):
                r=tuple(sorted(low+(a-1,)*k+(a,)*(n-k)+tail))
                out[r]+=comb(n,k)*c
    return tuple(out.items())

def clean(ds):
    return tuple(sorted(x for x in ds if x))

@lru_cache(None)
def internal(e,d):
    if e:
        return sum(n*internal(e[1:],clean(h))for h,n in ways(e[0],d))
    if not d:return 1
    return sum(n*internal((),clean(h))for h,n in ways(d[-1],d[:-1]))

@lru_cache(None)
def across(e,d,f,g):
    if sum(e)+sum(d)!=sum(f)+sum(g):return 0
    if e:
        return sum(n*across(e[1:],d,f,clean(h))for h,n in ways(e[0],g))
    if not d:return 1
    return sum(n*across((),d[:-1],(),clean(h))for h,n in ways(d[-1],tuple(sorted(f+g))))

def key(c,B,X,cols):
    sign=tuple(int(z==1)for z in X[3])
    ordinary=tuple(sorted((2*x.bit_count()-3,x>>3&1)for x in cols))
    return c,B,sign,ordinary

def count(c,B,sign,ordinary):
    g=tuple((d,s+1)for s,d in c)+tuple((d,1)for d,a in ordinary)
    sign=sign+tuple(a for d,a in ordinary)
    req=[]
    for d,v in g:
        assert (d+2-v)%2==0
        pos=(d+2-v)//2
        req.append([d-pos,pos])
    for (i,j),e in zip(pairs,B):
        req[i][sign[j]]-=e
        req[j][sign[i]]-=e
    if min(min(r)for r in req)<0:return 0
    def split(a,b):
        return tuple(clean(r[b] for r,s in zip(req[t],sign[t])if s==a) for t in (slice(5),slice(5,None)))
    return (internal(*split(0,0))*internal(*split(1,1))*
            across(*split(0,1),*split(1,0)))

def run():
    tests=set()
    for i,exc,ordinary,duals,labels,k in rowgroups():
        if i==14:
            assert exc[3]==(1,0)
            tests.update((exc,ordinary,d,e) for d in duals for e in subgraphs(labels,k))
    seen=set()
    hist=Counter()
    for exc,ordinary,d,A in sorted(tests):
        c,_=d
        for X,cols,B,rows in both(exc,ordinary,d,A):
            z=key(c,B,X,cols)
            if z in seen:continue
            seen.add(z)
            n=count(*z)
            group=prod(factorial(i)for i in Counter(z[3]).values())
            hist['types']+=1
            hist['positive']+=int(n!=0)
            hist['labeled']+=n
            hist['weight']+=Fraction(n,group)
    print(hist)

if __name__=='__main__':run()
