"""OpenAI Codex. Recover individual adjacency columns from grouped signatures."""
from stub_assign import banks,match,patterns,viable,projected,solutions,check,gram,intersections,records,lru_cache,digits,Counter
from corner_leaves import mix
from corner_stubs import domain,stubs,shifts,both,powers,transpose
from corner_transfer import feasible

@lru_cache(32768)
def signed_groups(exc,base,d):
    # base: number of ordinary neighbors for each exceptional row
    # d: base-five code of q
    groups=tuple(dict.fromkeys(exc))
    digits=[0]*4
    for i,(s,t) in enumerate(exc):
        k=d//powers[i]%5
        if k>base[i]:return None
        digits[groups.index((s,t))]+=k if s>0 else base[i]-k
    return tuple(digits)

@lru_cache(4096)
def filters(exc,o,w,A,with_masks=False):
    c=w[0]
    out={}
    base=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    for X,cols,B in {(X,cols,B)for X,cols,B,_ in both(exc,o,w,A)}:
        from isolated_corner import test
        if not test(exc,c,B,X,cols):continue
        C=domain(exc,c,B,X,cols)
        S=shifts(exc,c,X,A,B)
        tables=[]
        for j,m in enumerate(C):
            lookup={}
            shift=sum(S[i][j]*powers[i]for i in range(5))
            while m:
                p=(m&-m).bit_length()-1
                m&=m-1
                if any(p//powers[i]%5+S[i][j]<0 or p//powers[i]%5+S[i][j]>base[i] for i in range(5)):continue
                key=signed_groups(exc,base,p+shift)
                lookup[key]=lookup.get(key,0)|(1<<p)
            tables.append(lookup)
        out.setdefault((X,B),[]).append((tuple(tables),cols) if with_masks else tuple(tables))
    return out

@lru_cache(32768)
def compatible(exc,A,leaf,rows,C,S):
    R=tuple(mix(rows,31 if s==-1 else 0,d-k,t)
            for (s,d),k,t in zip(exc,stubs(A),leaf))
    return feasible(R,C,S)

def accept(exc,o,w,A,leaf,h,lo,hi):
    c=w[0]
    for T,variants in patterns(exc,o,w,A,True).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        X=tuple(tuple(s*x for x in row)for (s,d),row in zip(exc,T))
        Y=transpose(exc,c,X)
        if any(t and Y[j][i]<0 for i,t in enumerate(leaf)for j,(_,d)in enumerate(c)if not d):continue
        for v,B in variants:
            S=shifts(exc,c,X,A,B)
            for W in solutions(v,lo,hi):
                if not check(gram(lo,hi),W,intersections(T,c,B)):continue
                for table in filters(exc,o,w,A)[X,B]:
                    C=tuple(z.get(col[2:],0)for z,col in zip(table,W))
                    if not all(C):continue
                    for rows in banks(exc,o,c,T,B,A):
                        if match(lo,hi,W,rows) and compatible(exc,A,leaf,rows,C,S):
                            return True
    return False

def run(profile):
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=profile or not dual:continue
        hist['before']+=1
        hist['after']+=int(any(accept(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual))
        if hist['before']%500==0:print(hist,compatible.cache_info(),flush=True)
    print('PASS',profile,hist,compatible.cache_info())

if __name__=='__main__':
    import sys
    assert __debug__
    run(int(sys.argv[1]))
