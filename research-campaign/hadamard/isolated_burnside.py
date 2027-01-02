"""OpenAI Codex. Count all opposite graph classes under marked isomorphism."""
from isolated_orbits import preserving,rename,collect,count,Counter,pairs,lru_cache,factorial,prod
from itertools import product
from math import comb,gcd

@lru_cache(None)
def parts(n,m=1):
    if not n:return (((),1),)
    return tuple(((a,)+tail,factorial(n)//prod(v**t*factorial(t)for v,t in Counter((a,)+tail).items()))
                for a in range(m,n+1) for tail,_ in parts(n-a,a))

def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i in seen:continue
        j=i
        arr=[]
        while j not in seen:
            seen.add(j)
            arr.append(j)
            j=p[j]
        assert i==j
        yield tuple(arr)

def push(a,b,t,e,items):
    # Pick neighbor orbits from a-cycle, with demand b, side t, exception flag e.
    if not b:
        yield items,1
        return
    if not items:return
    (x,y,v,f),*rest=items
    h=gcd(a,x)
    cap=0 if e*f or (t==v and t>=0) else min(h,b//(x//h),y//(a//h))
    for j in range(cap+1):
        m=y-j*(a//h)
        for tail,c in push(a,b-j*(x//h),t,e,rest):
            yield ([(x,m,v,f)] if m else [])+tail,c*comb(h,j)

@lru_cache(120000)
def fixed(nodes):
    if not nodes:return 1
    (a,b,t,e),*rest=nodes
    if sum(x*y for x,y,z,w in nodes)%2:return 0
    if t>=0 and sum(x*y*(1-2*z)for x,y,z,w in nodes):return 0
    k=(a-1)//2 if t<0 and not e else 0
    maxdiam=int(t<0 and not e and a%2==0)
    total=0
    for i in range(maxdiam+1):
        for j in range(min((b-i)//2,k)+1):
            for tail,c in push(a,b-i-2*j,t,e,rest):
                total+=c*comb(k,j)*fixed(tuple(sorted(tail,reverse=True)))
    return total

def burn(c,B,sign,ordinary):
    degrees=[]
    for d,s in [(d,s)for s,d in c]:
        a=(d+1-s)//2
        degrees.append([d-a,a])
    for (i,j),e in zip(pairs,B):
        degrees[i][sign[j]]-=e
        degrees[j][sign[i]]-=e
    assert min(map(min,degrees))>=0
    classes=Counter(ordinary)
    aut=[p for p in preserving(c) if rename(B,sign,p)==(B,sign)]
    group=len(aut)*prod(factorial(v) for v in classes.values())
    features=Counter()
    for p in aut:
        small=[]
        for cycle in cycles(p):
            i=cycle[0]
            assert all(degrees[j]==degrees[i] for j in cycle)
            small.append((len(cycle),sign[i],*degrees[i],1))
        features[tuple(sorted(small))]+=1
    total=weights=0
    label=count(c,B,sign,ordinary)
    for chosen in product(*(parts(t) for t in classes.values())):
        big=[(v,s,(d-1)//2,(d+1)//2,0)
             for (d,s),(partition,_) in zip(classes,chosen)for v in partition]
        mult=prod(m for _,m in chosen)
        for small,num in features.items():
            nodes=big+list(small)
            bins=[[],[],[]]
            for a,s,neg,pos,e in nodes:
                for t,b in enumerate((neg,pos)):
                    if b:bins[s if s==t else 2].append((a,b,-1 if t==s else s,e))
            f=prod(fixed(tuple(sorted(z,reverse=True))) for z in bins)
            if len(nodes)==23:
                assert mult*num==1 and f==label
            total+=f*mult*num
            weights+=mult*num
    assert weights==group and total%group==0 and total>=label
    return total//group

def run():
    _,live=collect()
    seen=set()
    outputs=[]
    for c,B,s,o in sorted(live):
        b,w=min(rename(B,s,p) for p in preserving(c))
        z=c,b,w,o
        if z in seen:continue
        seen.add(z)
        outputs.append(burn(*z))
        print(len(outputs),outputs[-1],sum(outputs),fixed.cache_info(),flush=True)
    assert len(outputs)==32
    print('PASS',sum(outputs))

if __name__=='__main__':run()
