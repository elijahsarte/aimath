"""OpenAI Codex. Exhaustive comparison on signed graphs through five vertices."""
from slot_product import groups,simple,bip,hit,targets
from itertools import combinations,product
from random import Random
from slot_walk import extras
from stub_joint import records

def run():
    assert __debug__
    yes=no=cases=0
    rng=Random(814)
    for n in range(1,6):
        weight=[2*rng.randrange(-5,9)for _ in range(n)]
        edges=list(combinations(range(n),2))
        for k in range(n//2+1):
            right=[int(i<k)for i in range(n)]
            solutions={}
            for mask in range(1<<len(edges)):
                d=[[right[i],weight[i],0,0]for i in range(n)]
                v=0
                for t,(i,j)in enumerate(edges):
                    if mask>>t&1:
                        d[i][2+right[j]]+=1
                        d[j][2+right[i]]+=1
                        v+=weight[i]*weight[j]
                key=tuple(tuple(row)for row in d)
                solutions.setdefault(key,set()).add(v)
                cases+=1
            for key,s in solutions.items():
                for value in s:
                    assert hit(key,k,value)
                    yes+=1
                assert not hit(key,k,min(s)-1)
                no+=1
    seen=0
    for r,e in zip(records(),extras(),strict=True):
        D=targets(e,r[1],len(r[-2]))
        assert D%2==0
        seen+=1
    print('PASS',yes,no,cases,seen)

if __name__=='__main__':run()
