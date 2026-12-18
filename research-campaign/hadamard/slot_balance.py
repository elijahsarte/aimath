"""OpenAI Codex. Early simultaneous energy and walk feasibility by grouped totals."""
from functools import lru_cache
from paired_corner import stubs
from corner_transfer import shifts

def masses(exc,base,S,c,r,W):
    groups=tuple(dict.fromkeys(exc))
    raw=sum(a for (s,d),a in zip(exc,base)if s<0)
    vals=[]
    for j,((t,d),k,col)in enumerate(zip(c,r,W)):
        p=raw+sum(s*a for (s,_),a in zip(groups,col[2:]))-sum(row[j]for row in S)
        bits=p if t>0 else 5*k-p
        vals.append(k+3*(2*bits-3*k))
    return tuple(vals)

@lru_cache(8192)
def feasible(t,r,base,mass,req,energy):
    left=energy-base-4*sum(s*a for s,a in zip(t,mass))
    if left%4:return False
    target=left//4
    total={0}
    for j,(s,k,m,allowed)in enumerate(zip(t,r,mass,req)):
        if (m-k)%3 or m<4*k:return False
        rest=(m-k)//3-k
        def cap(label):
            return min(rest,sum(min(k,u)for i,(z,u)in enumerate(zip(t,r))if i!=j and z==label))
        low=m+4*(s*k-cap(-1))
        high=m+4*(s*k+cap(1))
        values=[s*v for v in allowed if low<=v<=high and (v-m)%4==0]
        if not values:return False
        total={a+b for a in total for b in values}
    return target in total

@lru_cache(16384)
def balance(exc,c,o,X,A,B,W,req,energy,pairs=False):
    r=tuple(d-k for (_,d),k in zip(c,stubs(B)))
    base=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    mass=masses(exc,base,shifts(exc,c,X,A,B),c,r,W)
    args=tuple(s for s,d in c),r,sum((1+3*d)**2 for d in o),mass,req,energy
    if not feasible(*args):return False
    if pairs:
        from slot_overlap import overlap
        if not overlap(*args):return False
        if pairs==2:
            from slot_residual import residual
            return residual(o,r,mass,req,energy)
    return True
