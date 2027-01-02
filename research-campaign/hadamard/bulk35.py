"""OpenAI Codex. Fix the exceptional vertices before filling the cubic bulk."""
from degree_label28 import inputs,survivors,degree_bounds,Counter
from edge_projection28 import walks,project,sandwich
from itertools import combinations
from completion28 import size


def refined(K,g):
    bulk=len(K)-1
    assert K[bulk][1]==3 and K[bulk][3]==0
    assert sorted(i for i,_,_ in g)==[i for i,_,_ in g]
    n=23-K[bulk][0]
    assert n<=8
    ext=[(1,*K[i][1:])for i,row,f in g[:n]]+[K[bulk]]
    need=[Counter(row)for i,row,f in g]
    fixed=[[]for _ in g]
    def visit(a):
        if a==n:
            assert all(sum(need[j].values())==need[j][bulk] for j in range(n,23))
            out=[(min(j,n),tuple(sorted(min(x,n) for x in fixed[j]))+(n,)*need[j][bulk],f)
                 for j,(i,row,f) in enumerate(g)]
            yield ext,out
            return
        source=g[a][0]
        if not any(need[a].values()):
            yield from visit(a+1)
            return
        t=next(k for k,v in need[a].items() if v)
        pool=[j for j in range(a+1,23) if g[j][0]==t and need[j][source]]
        d=need[a][t]
        need[a][t]=0
        for dest in combinations(pool,d):
            # Interchangeable vertices have identical original record and past.
            if any(j not in dest and k in dest and g[j]==g[k] and fixed[j]==fixed[k]
                   for j,k in combinations(pool,2)):continue
            for j in dest:
                need[j][source]-=1
                fixed[j].append(a)
                fixed[a].append(j)
            yield from visit(a)
            for j in dest:
                need[j][source]+=1
                fixed[j].pop()
                fixed[a].pop()
        need[a][t]=d
    yield from visit(0)


def first(m,stats):
    for i,(r,K,b,vs) in enumerate(inputs(m)):
        s=Counter()
        s['profiles']=1
        for L in survivors(K,b,s):
            if not degree_bounds(K,L):continue
            s['discrete']+=1
            delta=project(K,L)[-1]
            groups=[g for g in walks(K,L,s) if sandwich(K,g,delta,s)]
            s['lists']+=len(groups)
            s['matrices']+=bool(groups)
            for g in groups:
                yield i,K,g,delta
        print(i,s,flush=True)
        stats.update(s)


def final(stats):
    s=Counter()
    for i,K,g,delta in first(35,s):
        for E,h in refined(K,g):
            stats['fixed']+=1
            if not sandwich(E,h,delta,stats):continue
            stats['pass']+=1
            yield i,E,h,delta
    print('initial',s,flush=True)


def cells(E,h):
    bulk=len(E)-1
    return tuple(sorted((t,row.count(bulk)) for (i,row,f),t in Counter(h).items()
                        if i==bulk and bulk in row))


def records():
    stats=Counter()
    sizes=[]
    out=[]
    for i,E,h,delta in final(stats):
        n=len(E)-1
        fixed=[]
        for j,(a,row,f) in enumerate(h):
            assert a==min(j,n) and len(row)==E[a][1]
            fixed.extend([b,j] for b in row if b<min(j,n))
        assert len(set(tuple(x) for x in fixed))==len(fixed)
        for j,(a,row,f) in enumerate(h):
            actual=[min(x+y-j,n) for x,y in fixed if j in (x,y)]
            assert Counter(actual)==Counter(b for b in row if j<n or b<n)
        sizej=size(cells(E,h))
        sizes.append(sizej)
        out.append([i,n,[4*E[t][3]-1 for t,_,_ in h],fixed,sizej])
    print(stats,len(sizes),sum(sizes),max(sizes))
    assert stats=={'fixed':130,'sandwich':102,'pass':86}
    assert sum(sizes)==873402219
    return out


if __name__=='__main__':
    import sys,json
    from pathlib import Path
    text=json.dumps(records(),separators=(',',':'))+'\n'
    path=Path(__file__).with_suffix('.json')
    if '--export' in sys.argv:
        with path.open('x') as f:f.write(text)
    else:assert path.read_text()==text
