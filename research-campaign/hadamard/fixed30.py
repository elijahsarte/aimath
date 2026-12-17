"""OpenAI Codex. Exceptional adjacency enumeration at 30 edges."""
from collections import Counter
from itertools import combinations
from walk_even import inputs,contents
from completion28 import size
import json


def assignments(kinds,rows):
    bulk=max(kinds)
    need=[Counter(r) for r in rows]
    fixed=[[] for _ in rows]
    def visit(i):
        a=kinds[i]
        if a==bulk:
            yield tuple(tuple(v)for v in fixed)
            return
        b=next((j for j,v in need[i].items() if v),None)
        if b is None:
            yield from visit(i+1)
            return
        pool=[j for j in range(i+1,23) if kinds[j]==b and need[j][a]]
        d=need[i][b]
        need[i][b]=0
        for chosen in combinations(pool,d):
            if any(j not in chosen and k in chosen and rows[j]==rows[k] and fixed[j]==fixed[k]
                   for j,k in combinations(pool,2)):continue
            for j in chosen:
                fixed[j].append(i)
                fixed[i].append(j)
                need[j][a]-=1
            yield from visit(i)
            for j in chosen:
                fixed[j].pop()
                fixed[i].pop()
                need[j][a]+=1
        need[i][b]=d
    yield from visit(0)


def blocks():
    data=list(inputs(30))
    for idx,L,rows in json.loads(contents(30)):
        _,K,_,_=data[idx]
        kinds=[i for i,(t,*_) in enumerate(K) for _ in range(t)]
        r=[4*K[i][3]-1 for i in kinds]
        assert K[-1][1]==3 and K[-1][0]>=14
        for row in rows:
            assert len(row)==23 and all(len(a)==K[i][1] for a,i in zip(row,kinds))
            assert [[sum(a.count(j) for a,z in zip(row,kinds)if z==i) for j in range(len(K))] for i in range(len(K))]==L
            yield idx,r,kinds,row


def groups(fixed,d):
    classes={}
    for i,(f,k)in enumerate(zip(fixed,d)):
        if k:classes.setdefault((f,k),[]).append(i)
    cells=sorted((len(a),k,a) for (f,k),a in classes.items())
    return tuple((t,k)for t,k,_ in cells),[i for _,_,a in cells for i in a]


def checkrow(kinds,row,fixed):
    d=[len(a)-len(b) for a,b in zip(row,fixed)]
    for i,adj in enumerate(fixed):
        assert len(adj)==len(set(adj)) and i not in adj
        assert all(i in fixed[j] for j in adj)
        assert 0<=d[i]<=3 and (not d[i] or kinds[i]==max(kinds))
        assert Counter(row[i])==Counter([kinds[j] for j in adj]+[max(kinds)]*d[i])
    return d


def count():
    stats=Counter()
    for idx,r,kinds,row in blocks():
        stats[idx,'lists']+=1
        for f in assignments(kinds,row):
            stats[idx,'fixed']+=1
            d=[len(a)-len(b) for a,b in zip(row,f)]
            stats[idx,'outputs']+=size(groups(f,d)[0])
        if stats[idx,'lists']%1000==0:print(idx,stats[idx,'lists'],stats[idx,'fixed'],stats[idx,'outputs'],flush=True)
    print(stats)


if __name__=='__main__':count()
