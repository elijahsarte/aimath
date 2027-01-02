"""OpenAI Codex. Refine corner moment constraints by row pendant neighbors."""
from fixed30 import assignments,groups as cells,size,checkrow
from corner30 import sides,inputs,options,contents,json
from corner_transfer import both,subgraphs,Counter,stubs,shifts,domains,feasible,pick,lru_cache

@lru_cache(16384)
def mix(rows,flip,degree,leaves):
    low=pick(tuple(x for x in rows if x.bit_count()==2),flip)[leaves]
    high=pick(tuple(x for x in rows if x.bit_count()==3),flip)[degree-leaves]
    out=0
    while low:
        out|=high<<((low&-low).bit_length()-1)
        low&=low-1
    return out

def groups():
    data=list(inputs(30))
    for i,L,rows in json.loads(contents(30)):
        if i not in (9,14):continue
        r,K,b,vs=data[i]
        exc,ordinary=sides(r)
        assert set(ordinary)=={1,3}
        dual=tuple(sides(w)for w in options(r,K,vs,L,30))
        labels=tuple(j for j,(t,d,w,u) in enumerate(K) for _ in range(t))
        ids=tuple(sorted((ix for ix,k in enumerate(labels) if K[k][3]!=1),
                        key=lambda ix:(K[labels[ix]][3],K[labels[ix]][1])))
        assert tuple((K[labels[j]][3]-1,K[labels[j]][1])for j in ids)==exc
        for row in rows:
            key=tuple(tuple(row[j].count(labels[k])for k in ids)for j in ids)
            leaf=tuple(sum(K[a][1]==1 for a in row[j])for j in ids)
            graphs=subgraphs(tuple(labels[j]for j in ids),key)
            yield i,exc,ordinary,dual,graphs,leaf,labels,row

@lru_cache(None)
def test(exc,ordinary,dual,A,leaf):
    deg=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    assert all(x<=d for x,d in zip(leaf,deg))
    for X,cols,B,rows in both(exc,ordinary,dual,A):
        R=tuple(mix(rows,31 if s==-1 else 0,d,t)for (s,_),d,t in zip(exc,deg,leaf))
        C=domains(dual[0],cols,B)
        if feasible(R,C,shifts(exc,dual[0],X,A,B)):return True
    return False

def run():
    counts=Counter()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        counts[i,'before']+=bool(dual)
        if any(test(exc,o,w,A,leaf)for w in dual for A in graphs):
            counts[i,'after']+=1
        elif dual:
            for fixed in assignments(labels,row):
                degree=checkrow(labels,row,fixed)
                counts[i,'removed_assignments']+=1
                counts[i,'removed_outputs']+=size(cells(fixed,degree)[0])
    assert [counts[i,k]for i in (9,14) for k in ('before','after')]==[16540,16471,3871,3871]
    print(counts,test.cache_info())

if __name__=='__main__':run()
