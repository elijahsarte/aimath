"""OpenAI Codex — cross-test the projected b,d images."""
from walk_four import mutual,Counter
from functools import lru_cache

def profile(K,g):
    U=sum(t*u for t,_,__,u,d in K)
    for k,r,_ in g:
        _,_,_,u,d=K[k]
        x=23*u-U-d+4*sum(K[j][3] for j in r)
        y=24*d-50+4*sum(K[j][4] for j in r)
        yield u,d,x,y

@lru_cache(None)
def supports(p):
    s={(0,0,0,0)}
    for u,d,x in p:
        s.update([(i+1,j+u,k+d,l+x) for i,j,k,l in s if i<13])
    a,b,c=map(sum,zip(*p))
    return {(2*i-23,2*j-a,2*k-b,2*l-c)for i,j,k,l in s if i in (9,11,13)}

def test(K,g):
    p=list(profile(K,g))
    return supports(tuple(sorted((u,d,x)for u,d,x,y in p))),{(4*u-1,d+u,x,y) for u,d,x,y in p}

def pairs():
    for K,g,opts in mutual():
        s,p=test(K,g)
        ok=[]
        for H,h in opts:
            t,q=test(H,h)
            if p<=t and q<=s:ok.append((H,h))
        if ok:yield K,g,ok

if __name__=='__main__':
    z=list(pairs()); print(len(z),sum(len(t)for _,__,t in z),supports.cache_info())

def isolates(K,g):
    # Enumerate isolate column supports, aggregating by neighbor tuples.
    sizes=Counter((i,r) for i,r,_ in g)
    classes=sorted(sizes,key=sizes.get)
    a=[sizes[k]for k in classes]
    U=sum(t*u for t,_,__,u,d in K)
    target=[9,(-1+U)//2,(-23-U+50)//2]+[t*((d-1-u)//2)for t,_,__,u,d in K]
    assert 2*target[1]==U-1 and 2*target[2]==27-U
    weights=[[1,K[i][3],K[i][4]]+[r.count(k) for k in range(len(K))] for i,r in classes]
    def rec(j,v):
        if j==len(a):
            if not any(v):yield ()
            return
        for t in range(min(a[j],v[0])+1):
            w=[x-y*t for x,y in zip(v,weights[j])]
            if min(w[2:])>=0:
                for b in rec(j+1,w):yield (t,)+b
    return a,list(rec(0,target))

def cliques(a,opt,t):
    def match(p,q):
        return sum(max(x+y-n,0)for x,y,n in zip(p,q,a))<=3<=sum(map(min,p,q))
    def visit(opts,count):
        if not count:return True
        return any(visit([q for q in opts[i:] if match(p,q)],count-1) for i,p in enumerate(opts))
    return visit(opt,t)

def both():
    for K,g,o in pairs():
        a,opts=isolates(K,g)
        keep=[]
        for H,h in o:
            if cliques(a,opts,sum(t for t,_,__,u,d in H if not d)):keep.append((H,h))
        if keep:yield K,g,keep
