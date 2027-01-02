"""OpenAI Codex. Simultaneous ordinary graph feasibility and dual column energy."""
from itertools import combinations,product
from functools import lru_cache
from isolated_corner import internal,across
from corner_gram import projected
from paired_corner import signed

@lru_cache(4096)
def norm(exc,n,A,leaf,h,c,B):
    G,_=projected(exc,n,A,leaf,h)
    v=tuple(d for s,d in exc)+(1,3)
    total=sum(a*b*t for a,row in zip(v,G) for b,t in zip(v,row))
    return total-sum((1+23*s+3*d+4*x)**2 for (s,d),x in zip(c,signed(c,B)))

@lru_cache(8192)
def class_states(n,b,signs,t,x):
    # signs distinguish negative and positive neighbors. Unsplit uses slot zero.
    initial=(b,0) if not any(signs) else ((b-1)//2,(b+1)//2)
    states={((0,*initial),)*n}
    for s,label,k in zip(signs,t,x):
        if not k:continue
        new=set()
        for rows in states:
            for pick in combinations(range(n),k):
                r=list(rows)
                for i in pick:
                    u,a,z=r[i]
                    a-=int(s<=0)
                    z-=int(s>0)
                    if min(a,z)<0:break
                    r[i]=(u+label,a,z)
                else:new.add(tuple(sorted(r)))
        states=new
    return {(sum((1+3*b+4*u)**2 for u,a,z in rows), tuple(a for u,a,z in rows),
             tuple(z for u,a,z in rows)) for rows in states}

@lru_cache(16384)
def allows(cols,isolated,signs,t,x,target):
    keys=sorted(set(cols))
    choices=[]
    for m,row in zip(keys,zip(*x)):
        opts=class_states(cols.count(m),2*m.bit_count()-3,signs,t,row)
        if not opts:return False
        choices.append(opts)
    for selection in product(*choices):
        if sum(y for y,neg,pos in selection)!=target:continue
        if isolated is None:
            if internal((0,)*5+sum((a for _,a,b in selection),())):return True
            continue
        def seq(left,right):
            return (0,)*5+sum((z[1+right]for m,z in zip(keys,selection)if (m>>isolated&1)==left),())
        if internal(seq(0,0)) and internal(seq(1,1)) and across(seq(0,1),seq(1,0)):return True
    return False

def energy(cols,isolated,X,c,choices,target):
    signs=tuple(X[isolated]) if isolated is not None else (0,)*5
    t=tuple(s for s,d in c)
    return any(allows(cols,isolated,signs,t,x,target) for x in product(*choices))
