"""OpenAI Codex. Burnside census via degree demands on vertex cycles."""
from functools import cache
from math import comb, factorial, gcd, prod
from collections import Counter
import json
from remaining_blocks import core
from quintic_r82_checks import low_catalog, profiles, perms, degrees

def classes(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for tail in classes(n-i,i):
            yield (i,)+tail

def size(parts):
    return factorial(sum(parts))//prod(i**m*factorial(m) for i,m in Counter(parts).items())

def distribute(a,need,sites,cap=0):
    # One cycle of length a. Each site is a major cycle (length,free,limit).
    if not sites:
        if not need:
            yield (),1
        return
    b,free,limit=sites[0]
    g=gcd(a,b)
    for j in range(min(g,need*g//b,free*g//a)+1):
        f=free-j*a//g
        bound=min(limit,cap) if cap and j else limit
        if cap and 5-f>bound:
            continue
        for rest,m in distribute(a,need-j*b//g,sites[1:],cap):
            yield ((b,f,bound),)+rest,m*comb(g,j)

@cache
def major(sites):
    if not sites:
        return 1
    if sites[-1][0]==1:
        return core.degree_count(tuple(sorted(f for b,f,_ in sites)))
    a,need,_=sites[-1]
    total=0
    for diam in range(1+(a%2==0)):
        for j in range((a-1)//2+1):
            rem=need-diam-2*j
            if rem<0:
                break
            for rest,m in distribute(a,rem,sites[:-1]):
                total+=m*comb((a-1)//2,j)*major(tuple(sorted(rest)))
    return total

@cache
def fixed(low,sites):
    if not low:
        return major(tuple(sorted((b,f,0) for b,f,_ in sites)))
    if sum(a*r for d,a,r in low)>sum(b*(limit+f-5) for b,f,limit in sites):
        return 0
    d,a,r=low[0]
    return sum(m*fixed(low[1:],tuple(sorted(rest))) for rest,m in distribute(a,r,sites,d-1))

def census(ds,edges):
    h=degrees(len(ds),edges)
    types=Counter()
    for p in perms(ds):
        if {tuple(sorted((p[i],p[j]))) for i,j in edges}!=set(edges):
            continue
        seen=set()
        cycles=[]
        for i,d in enumerate(ds):
            if i in seen:
                continue
            j=i
            a=0
            while j not in seen:
                seen.add(j)
                a+=1
                j=p[j]
            cycles.append((d,a,d-h[i]))
        types[tuple(sorted(cycles))]+=1
    n=13-len(ds)
    s=identity=0
    for parts in classes(n):
        sites=tuple((a,5,3) for a in parts)
        for low,count in types.items():
            val=fixed(low,sites)
            if len(parts)==n and len(low)==len(ds):
                identity=val
            s+=val*count*size(parts)
    order=sum(types.values())*factorial(n)
    assert order and s%order==0
    return identity,s//order

def remaining():
    read=lambda i: json.loads((core.ROOT/f'results/R{i}.json').read_text())
    prior=read(87)['cover']
    done={tuple(r['low']) for i in range(65,69) for r in read(i)['thirteen']}
    done.update(tuple(prior[k+'_profile']) for k in ('partial','r76','r78','r79','r82'))
    ds=tuple(prior['r82_profile'])
    ref=read(82)
    labels={str(r['low']):r['labeled'] for r in ref['catalog']}
    for row in ref['census']:
        assert census(ds,tuple(map(tuple,row['low'])))==(labels[str(row['low'])],row['graph_orbits'])
    todo={d for d,_,_ in profiles(5,13)}-done
    assert len(todo)==9
    return sorted(todo)

if __name__=='__main__':
    assert __debug__
    for d in remaining():
        rows=[(low,*census(d,low)) for low,_ in low_catalog(d,13)]
        print(d,len(rows),sum(r[1] for r in rows),sum(r[2] for r in rows),flush=True)
