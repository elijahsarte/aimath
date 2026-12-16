"""OpenAI Codex. Compare marked graph witnesses with cycle partitions."""
from all_masks27 import candidates
from marked_graphs27 import graphs
from itertools import permutations, product
from collections import Counter


def all_cycles(nodes):
    if not nodes:
        yield ()
        return
    for k in range(3,len(nodes)+1):
        for mid in permutations(nodes[1:],k-1):
            if mid[0]>mid[-1]:continue
            ring=(nodes[0],)+mid
            rest=tuple(i for i in nodes if i not in ring)
            edges=tuple(zip(ring,ring[1:]+ring[:1]))
            for tail in all_cycles(rest):yield edges+tail


def signature(rows):
    groups={}
    for i,(_,m,h,_) in enumerate(rows):
        if h:groups.setdefault(m,[]).append(i)
    order=sum(groups.values(),[])
    transforms=[dict(zip(order,sum(p,())))for p in product(*(permutations(t)for t in groups.values()))]
    def canon(E):
        return min(tuple(sorted((min(z[i],z[j]),max(z[i],z[j]))for i,j in E))for z in transforms)
    return canon

if __name__=='__main__':
    g=[(0,(0,0),0)]*8+[(1,(),0)]*2
    C=Counter()
    for rows in candidates(g,(8,2),[(4,1)],4):
        canon=signature(rows)
        actual={canon([(i,j)for i,adj in enumerate(E)for j in adj if j>i])for E in graphs(rows)}
        expected=set()
        for E in all_cycles(tuple(i for i,(_,_,r,_)in enumerate(rows)if r)):
            C['cycles']+=1
            if all(rows[E[l-1][0]][1]^rows[E[l][1]][1]==15
                   for l in range(1,8)if E[l-1][1]==E[l][0]):
                adj=[[]for _ in rows]
                for i,j in E:adj[i].append(j);adj[j].append(i)
                if all(rows[a[0]][1]^rows[a[1]][1]==15 for a in adj if a):
                    expected.add(canon(E))
        assert actual==expected
        C['orbits']+=len(actual)
        C['markings']+=1
    print(C)
