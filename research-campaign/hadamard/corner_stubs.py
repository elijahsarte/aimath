"""OpenAI Codex. Require an attainable exceptional-stub total at every digit."""
from corner30 import inputs
from corner_gram import groups,projected,matrix,viable
from corner_transfer import powers,shifts,stubs,both,lru_cache,Counter
from isolated_filter import domain,test,transpose

@lru_cache(8192)
def sums(values):
    D=[set() for _ in range(len(values)+1)]
    D[0].add(0)
    for i,x in enumerate(values):
        for k in range(i,-1,-1):
            D[k+1].update(y+x for y in D[k])
    return tuple(tuple(sorted(z))for z in D)

@lru_cache(2048)
def scalars(weights,D):
    out=set()
    while D:
        x=(D&-D).bit_length()-1
        out.add(sum(w*(x//p%5)for w,p in zip(weights,powers)))
        D&=D-1
    return tuple(sorted(out))

@lru_cache(65536)
def attain(lo,hi,a,b):
    return frozenset(x+y for x in sums(lo)[a]for y in sums(hi)[b])

@lru_cache(1024)
def patterns(exc,o,w,A,joint=False):
    c=w[0]
    groups=tuple(dict.fromkeys(exc))
    weights=tuple(s*9**groups.index((s,d))for s,d in exc)
    n=o.count(1)
    r=tuple(d-v for (_,d),v in zip(exc,stubs(A)))
    start=-sum(t*d for t,d in zip(weights,r)if t<0)
    tables={}
    seen=set()
    for X,cols,B,rows in both(exc,o,w,A):
        z=X,cols,B
        if z in seen:continue
        seen.add(z)
        if not test(exc,c,B,X,cols):continue
        C=domain(exc,c,B,X,cols)
        T=matrix(exc,c,X,B)
        S=shifts(exc,c,X,A,B)
        choices=[]
        for j,(t,h)in enumerate(c):
            a=(n+T[5][j]*t)//2
            b=(18-n+T[6][j]*t)//2
            off=start+sum(g*row[j]for g,row in zip(weights,S))
            choices.append((a,b,tuple(off+v for v in scalars(weights,C[j]))))
        if joint:
            tables.setdefault(T,set()).add((tuple(choices),B))
        else:
            tables.setdefault(T,set()).add(tuple(sorted(choices,key=lambda item:len(item[2]))))
    return tables

def compatible(exc,o,w,A,leaf,h,lo,hi):
    for T,variants in patterns(exc,o,w,A).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        for v in variants:
            if all(not attain(lo,hi,a,b).isdisjoint(z)for a,b,z in v):
                return True
    return False

def run(compare=False):
    data=list(inputs(30))
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        n=o.count(1)
        K=data[i][1]
        letters=tuple(sorted(set(labels[:5]), key=lambda j:(K[j][3],K[j][1])))
        assert tuple((K[j][3]-1,K[j][1])for j in letters)==tuple(dict.fromkeys(exc))
        assert len(letters)==len(set(exc))
        values=[sum(9**letters.index(k) for k in r if k in letters)for r in row[5:]]
        lo=tuple(sorted(values[:n]))
        hi=tuple(sorted(values[n:]))
        h=sum(q.count(labels[5]) for q in row[5:5+n])
        hist[i,'before']+=int(bool(dual))
        success=any(compatible(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual)
        hist[i,'after']+=int(success)
        if compare and dual and not success:
            from corner_leaves import test as check
            from isolated_leaves import ok
            earlier=check if i==9 else ok
            hist[i,'new']+=int(any(earlier(exc,o,w,A,leaf)for w in dual for A in graphs))
    print(hist,patterns.cache_info())

if __name__=='__main__':
    import sys
    run('--compare' in sys.argv)
