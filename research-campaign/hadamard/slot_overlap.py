"""OpenAI Codex. Weighted common-neighbor constraints on five exceptional sites."""
from functools import lru_cache
from itertools import product

def cross(r,x):
    # Cross counts form a 3 by 2 table with cell bounds min(r_i,r_j).
    if sum(x[:3])!=sum(x[3:]):return False
    low=high=0
    for i in range(3):
        lo=max(0,x[i]-min(r[i],r[4]))
        hi=min(x[i],r[i],r[3])
        if lo>hi:return False
        low+=lo
        high+=hi
    return low<=x[3]<=high

@lru_cache(8192)
def possible(r,cap,domains,target):
    # Like-sign pair multiplicities between 01, 02, 12 and 34.
    limits=tuple(range(1+min(r[i],r[j],cap[i],cap[j]))for i,j in ((0,1),(0,2),(1,2),(3,4)))
    for a,b,c,d in product(*limits):
        total=a+b+c+d-target
        if total<0:continue
        h=(a+b,a+c,b+c,d,d)
        if max(h[i]-cap[i]for i in range(5))>0:continue
        choices=[tuple(u-z for z in q if 0<=u-z<=min(t-u,total))
                 for u,q,t in zip(h,domains,cap)]
        if not all(choices):continue
        for x,y,w in product(choices[0],choices[1],choices[3]):
            if total-x-y not in choices[2] or total-w not in choices[4]:continue
            if cross(r,(x,y,total-x-y,w,total-w)):return True
    return False

def overlap(t,r,base,mass,req,energy):
    assert t==(-1,-1,-1,1,1)
    lhs=energy-base-8*sum(s*a for s,a in zip(t,mass))-16*sum(r)
    if lhs%32:return False
    cap=tuple((m-k)//3-k for k,m in zip(r,mass))
    domains=tuple(tuple(sorted(s*(v-m)//4-k for v in allowed if (v-m)%4==0))
                  for s,k,m,allowed in zip(t,r,mass,req))
    return possible(r,cap,domains,lhs//32)
