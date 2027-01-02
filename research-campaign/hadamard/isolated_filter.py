"""OpenAI Codex. Restrict available neighbors by isolated opposite vertices."""
from isolated_corner import test,transpose,both,rowgroups,subgraphs,Counter,stubs,shifts,feasible,pairs,lru_cache
from corner_transfer import pick

@lru_cache(65536)
def domain(axis,exc,edges,X,cols):
    isolates=[i for i,(s,d)in enumerate(axis)if not d]
    assert all(axis[i][0]==1 for i in isolates)
    out=[]
    for j,((s,d),k) in enumerate(zip(exc,stubs(edges))):
        # Ordinary l needs (b_l-1)/2 negative and (b_l+1)/2 positive neighbors.
        pool=tuple(x for x in cols if x.bit_count()>2 or all(X[i][j]==1 for i in isolates))
        out.append(pick(pool,31 if s<0 else 0)[d-k])
    return tuple(out)

def run():
    tests=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        if i==14:
            tests.update((exc,ordinary,d,e) for d in duals for e in subgraphs(labels,key))
    count=Counter()
    for exc,ordinary,d,A in sorted(tests):
        c,_=d
        before=count['kept']
        for X,cols,B,rows in both(exc,ordinary,d,A):
            count['cases']+=1
            if not test(exc,c,B,X,cols):continue
            Y=transpose(exc,c,X)
            if not test(c,exc,A,Y,rows):continue
            R=domain(c,exc,A,Y,rows)
            C=domain(exc,c,B,X,cols)
            if feasible(R,C,shifts(exc,c,X,A,B)):
                count['kept']+=1
        count['nonempty']+=int(count['kept']>before)
    print(count)

if __name__=='__main__':run()
