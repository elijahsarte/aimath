"""OpenAI Codex. Compare cellwise second norms with all small graph realizations."""
from slot_norm import norms
from itertools import combinations
from random import Random

def run():
    assert __debug__
    rng=Random(126)
    count=0
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        for trial in range(12):
            labels=tuple(rng.randrange(1+trial%3) for i in range(n))
            weight=tuple(rng.randrange(-2,4) for i in range(n))
            seen={}
            for m in range(1<<len(edges)):
                adj=[[] for _ in labels]
                for k,(i,j) in enumerate(edges):
                    if m>>k&1:
                        adj[i].append(j)
                        adj[j].append(i)
                row=tuple(tuple(sorted(labels[j]for j in nn))for nn in adj)
                val=sum(weight[i]*weight[j]*(24*(i==j)-1+4*(j in adj[i]))
                        for i in range(n)for j in range(n))
                seen.setdefault(row,set()).add(val)
            for row,vals in seen.items():
                assert set(norms(labels,row,weight))==vals
                count+=1
    print('PASS',count)

if __name__=='__main__':run()
