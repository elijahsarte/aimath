"""OpenAI Codex. Cached multisets of neighbor lists for the two-center 34-edge case."""
from degree_label28 import inputs, survivors, Counter, local_lists
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod


@lru_cache(maxsize=4096)
def fast(t,i,d,counts,D):
    if not d:
        assert not sum(counts)
        return (((),)*t,)
    order=sorted((j for j,n in enumerate(counts)if n),key=counts.__getitem__)
    opts=[r for r in combinations_with_replacement(order,d)
          if all(r.count(j)<=min(counts[j],D[j]-(i==j))for j in set(r))]
    choices={j:[]for j in order}
    for k,r in enumerate(opts):choices[r[0]].append((k,r))

    @lru_cache(None)
    def visit(left,first,stock):
        if not left:
            assert not any(stock)
            return ((),)
        j=next(j for j in order if stock[j])
        out=[]
        for k,r in choices[j]:
            if k<first:continue
            rem=list(stock)
            for v in r:rem[v]-=1
            if min(rem)<0:continue
            if any(rem[v]>left*d-d for v in order):continue
            if rem[j] and rem[j]>(left-1)*r.count(j):continue
            for tail in visit(left-1,k,tuple(rem)):out.append((r,)+tail)
        return tuple(out)
    return visit(t,0,counts)


def assess():
    for idx,(r,K,b,vs)in enumerate(inputs(34)):
        s=Counter()
        D=tuple(t for t,d,w,u in K)
        for L in survivors(K,b,s):
            choices=[]
            for i,(t,d,w,u) in enumerate(K):
                key=t,i,d,tuple(L[i]),D
                rows=fast(*key)
                if t<=6:assert rows==tuple(local_lists(*key))
                choices.append(len(rows))
            s['walks']+=prod(choices)
            s['max']=max(s['max'],prod(choices))
        print(idx,s,flush=True)


def screen():
    from types import FunctionType
    from edge_projection28 import walks,project,sandwich
    results=[]
    check=FunctionType(walks.__code__,dict(walks.__globals__,local_lists=fast))
    for idx,(r,K,b,vs)in enumerate(inputs(34)):
        if idx==1:
            assert [(t,d,u)for t,d,x,u in K]==[(2,4,0),(3,2,0),(8,3,-1),(10,3,1)]
        s=Counter()
        for L in survivors(K,b,s):
            delta=project(K,L)[-1]
            before=s['survive']
            for g in check(K,L,s):
                if sandwich(K,g,delta,s):
                    s['survive']+=1
                    assert idx==1
                    results.append([L,[row for i,row,f in g]])
            s['live']+=s['survive']>before
        print(idx,s,flush=True)

    assert idx==17
    assert len(results)==187 and len({str(L)for L,rows in results})==23
    return results


if __name__=='__main__':
    import sys,json
    from pathlib import Path
    if '--lists' in sys.argv:assess()
    else:
        text=json.dumps(screen(),separators=(',',':'))+'\n'
        path=Path(__file__).with_suffix('.json')
        if '--export' in sys.argv:
            with path.open('x') as f:f.write(text)
        else:assert path.read_text()==text
