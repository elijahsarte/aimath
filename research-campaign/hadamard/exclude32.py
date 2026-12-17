"""OpenAI Codex. Exact modular exclusion of the eight two-center lists at 32 edges."""
from typed_cell import initial,branches,size,Counter
from walk_even import inputs,contents
from completion28 import reduce
import json


def graphs(cells,order,edges):
    if not cells:
        yield edges
        return
    for groups,removed,chosen in branches(cells):
        child=tuple(g[:4]for g in groups)
        if not size(child):continue
        new=[order[i]for t,d,c,r,a in groups for i in range(a,a+t)]
        more=[(order[0],order[j])for j in chosen]
        yield from graphs(child,new,edges+more)


def replay():
    data=list(inputs(32))
    counts=Counter()
    totals=[]
    for idx,L,rows in json.loads(contents(32)):
        K=data[idx][1]
        types=[i for i,(t,*_) in enumerate(K)for _ in range(t)]
        r=[4*K[i][3]-1 for i in types]
        for row in rows:
            counts[idx]+=1
            cells,order=initial(types,row)
            assert len(order)==23 and sorted(order)==list(range(23))
            H=[[23*(24*(i==j)-1)-x*y for j,y in enumerate(r)]for i,x in enumerate(r)]
            count=0
            for edges in graphs(cells,order,[]):
                A=[line[:] for line in H]
                neigh=[[]for _ in range(23)]
                for i,j in edges:
                    assert i!=j and j not in neigh[i]
                    A[max(i,j)][min(i,j)]+=92
                    neigh[i].append(j)
                    neigh[j].append(i)
                assert len(edges)==32
                assert all(sorted(types[j]for j in v)==sorted(p)for v,p in zip(neigh,row))
                assert reduce(A,23,0),(idx,edges)
                count+=1
            assert count==size(cells)
            totals.append(count)
            print(idx,count,flush=True)
    assert counts=={0:3,6:5}
    print(totals,sum(totals))


if __name__=='__main__':replay()
