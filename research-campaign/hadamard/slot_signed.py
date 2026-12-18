"""OpenAI Codex. Signed ordinary realization with only degree and isolated bit retained."""
from functools import lru_cache
from itertools import product
from slot_walk import allows
from slot_balance import masses
from corner_transfer import stubs,shifts

@lru_cache(8192)
def allocations(keys,caps,k,m,p,sign):
    # The representative mask retains the isolated sign as bit zero.
    out=[]
    def rec(i,n,mass,positive,counts):
        if min(n,positive,n-positive)<0 or mass<4*n or mass>16*n:return
        if i==len(keys):
            if n==0:out.append(counts)
            return
        key=keys[i]
        b=2*key.bit_count()-3
        limit=0 if b==1 and sign<0 else min(n,caps[i])
        for z in range(limit+1):
            rec(i+1,n-z,mass-z*(1+3*b),positive-z*(key&1),counts+(z,))
    rec(0,k,m,p,())
    return tuple(out)

@lru_cache(8192)
def projection(cols,signs,r,mass,pos,target,req):
    keys=tuple(sorted(set(cols)))
    caps=tuple(cols.count(a)for a in keys)
    bins=[allocations(keys,caps,k,m,p,s)for k,m,p,s in zip(r,mass,pos,signs)]
    t=(-1,-1,-1,1,1)
    return any(allows(cols,0,signs,t,x,target,req)for x in product(*bins))

def signed(exc,c,X,A,B,W,cols,energy,req):
    iso=[i for i,(_,d)in enumerate(exc)if not d]
    if not iso:return True
    i,=iso
    assert exc[i][0]==1 and tuple(t for t,d in c)==(-1,-1,-1,1,1)
    r=tuple(d-k for (_,d),k in zip(c,stubs(B)))
    base=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    S=shifts(exc,c,X,A,B)
    pos=tuple(-z if t>0 else k+z for k,z,(t,_)in zip(r,S[i],c))
    mass=masses(exc,base,S,c,r,W)
    # Canonicalize every bit other than the isolated one.
    def rep(m):
        p=m>>i&1
        return p+2*((1<<(m.bit_count()-p))-1)
    return projection(tuple(sorted(map(rep,cols))),X[i],r,mass,pos,energy,req)
