"""OpenAI Codex. Exact ordinary graph projection before individual mask assignment."""
from functools import lru_cache
from itertools import combinations, product
from isolated_corner import internal

labels=(-1,-1,-1,1,1)
sets=tuple(z for size in range(1,4)for z in combinations(range(5),size))

@lru_cache(8192)
def graphical(deg):
    return internal((0,)*5+deg)

@lru_cache(32768)
def finish(k,counts,domains,target,degs,lower):
    # One degree-three vertex per step. The unused vertices have empty masks.
    if any(x>k for x in counts)or sum(counts)>3*k:return False
    if not all(domains):return False
    if not any(counts):
        return target==0 and graphical(tuple(sorted(degs+(3,)*k)))
    j=next(i for i,x in enumerate(counts)if x)
    for h in range(lower,len(sets)):
        z=sets[h]
        if z[0]!=j or not all(counts[i]for i in z):continue
        rem=tuple(x-int(i in z)for i,x in enumerate(counts))
        delta=tuple((labels[i]*sum(labels[l]for l in z)-1 if i in z else 0)
                    for i in range(5))
        nxt=tuple(tuple(q-u for q in group if abs(q-u)<=2*x)
                  for group,u,x in zip(domains,delta,rem))
        if finish(k-1,rem,nxt,target-sum(delta)//2,
                  tuple(sorted(degs+(3-len(z),))),h if rem[j]else 0):return True
    return False

@lru_cache(8192)
def residual(o,r,mass,req,energy):
    assert set(o)<={1,3,5}
    n1,n3,n5=(o.count(k)for k in (1,3,5))
    base=sum((1+3*d)**2 for d in o)
    lhs=energy-base-8*sum(s*a for s,a in zip(labels,mass))-16*sum(r)
    if lhs%32 or any((m-4*k)%6 for k,m in zip(r,mass)):return False
    options=[]
    for k,m in zip(r,mass):
        p=(m-4*k)//6
        options.append(tuple(combinations(range(n5),f)for f in range(min(n5,k)+1)
                             if 0<=p-2*f<=n3 and 0<=k-p+f<=n1))
    choices=[tuple(a for family in group for a in family)for group in options]
    for masks in product(*choices):
        counts=tuple((m-4*k)//6-2*len(z)for k,m,z in zip(r,mass,masks))
        leaves=sum(r)-sum(counts)-sum(map(len,masks))
        if leaves>n1:continue
        loads=tuple(sum(labels[i]for i,z in enumerate(masks)if l in z)for l in range(n5))
        delta=tuple(sum(s*loads[l]-1 for l in z)for s,z in zip(labels,masks))
        domains=tuple(tuple(sorted(s*(v-m)//4-k-u for v in values
                              if (v-m)%4==0 and abs(s*(v-m)//4-k-u)<=2*x))
                      for s,k,m,values,u,x in zip(labels,r,mass,req,delta,counts))
        degs=(1,)*(n1-leaves)+tuple(5-sum(l in z for z in masks)for l in range(n5))
        if finish(n3,counts,domains,lhs//32-sum(delta)//2,degs,0):return True
    return False
