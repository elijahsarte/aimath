"""OpenAI Codex. Recover joint opposite attachments by signed ordinary capacities."""
from functools import lru_cache
from collections import Counter
from corner_transfer import stubs,shifts

@lru_cache(8192)
def selections(cols,k,positive):
    # Return counts of selected copies from each distinct mask class.
    keys=tuple(sorted(set(cols)))
    counts=Counter(cols)
    masks=tuple((x,counts[x]) for x in keys)
    def visit(i,n,left):
        if any(a<0 or a>n for a in left):return
        if n==0:
            yield (0,)*(len(masks)-i)
            return
        if i==len(masks):return
        m,z=masks[i]
        for t in range(min(n,z)+1):
            rest=tuple(a-t*(m>>j&1)for j,a in enumerate(left))
            for r in visit(i+1,n-t,rest):yield (t,)+r
    return tuple(visit(0,k,positive))

def fit(available,bins):
    if not bins:return True
    for row in bins[0]:
        rest=tuple(v-u for v,u in zip(available,row))
        if min(rest)>=0 and fit(rest,bins[1:]):return True
    return False

@lru_cache(16384)
def slots(exc,c,X,A,B,cols,D,graphical=False,energy_target=None,walk_target=None,edge_target=None):
    a=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    S=shifts(exc,c,X,A,B)
    masks=tuple(sorted(set(cols)))
    isolated=[i for i,(s,d) in enumerate(exc) if d==0]
    assert len(isolated)<=1 and all(exc[i][0]==1 for i in isolated)
    bins={}
    choices=[]
    for j,((t,d),k) in enumerate(zip(c,stubs(B))):
        need=d-k
        p=tuple((D[i][j] if s>0 else a[i]-D[i][j])-S[i][j]
                for i,(s,_)in enumerate(exc))
        positive=tuple(y if t>0 else need-y for y in p)
        opts=selections(cols,need,positive)
        if not opts:return False
        choices.append(opts)
        bins.setdefault(X[isolated[0]][j] if isolated else 0,[]).append(opts)
    if walk_target is not None:
        from slot_walk import walk
        return walk(cols,isolated[0] if isolated else None,X,c,choices,energy_target,walk_target,edge_target)
    if energy_target is not None:
        from slot_energy import energy
        return energy(cols,isolated[0] if isolated else None,X,c,choices,energy_target)
    if graphical:
        from balanced_slots import complete
        i=isolated[0] if isolated else None
        groups=tuple(tuple(bins.get(s,())) for s in ((-1,1) if isolated else (0,)))
        return complete(cols,i,groups)
    for s,group in bins.items():
        cap=tuple(cols.count(m)*((2*m.bit_count()-3+s)//2 if s else 2*m.bit_count()-3)
                  for m in masks)
        if not fit(cap,sorted(group,key=len)):return False
    return True

if __name__=='__main__':
    from stub_joint import records,both
    seen=set()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=14:continue
        for A in graphs:
            for w in dual:
                if (exc,w,A) in seen:continue
                seen.add((exc,w,A))
                for X,cols,B,_ in both(exc,o,w,A)[::1000]:
                    for t,d in w[0]:
                        assert 0<=d<=4
    print('PASS',len(seen))
