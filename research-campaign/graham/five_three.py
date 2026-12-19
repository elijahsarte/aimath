"""OpenAI Codex. Three Z-only donors and two occupied destinations."""
from itertools import permutations

def partitions(p=(),n=3):
    if len(p)==2*n:
        yield p
        return
    for v in range(max(p,default=-1)+2):
        if len(p)%2 and v==p[-1]:
            continue
        yield from partitions(p+(v,),n)

def works(p,targets):
    pairs=[p[i:i+2] for i in range(0,len(p),2)]
    edges=[set(p[::2]),set(p[1::2])]
    return any(all(r[i] in pairs[i] and r[i] in edges[t[i]] for i in range(len(pairs)))
               for r in permutations(sorted(set(p)),len(pairs))
               for t in set(permutations(targets)))

if __name__=='__main__':
    assert __debug__
    from collections import Counter
    c=Counter()
    for p in partitions():
        a=works(p,(0,0,1))
        b=works(p,(0,1,1))
        c[a,b]+=1
        assert a==(len(set(p))>=3 and len(set(p[::2]))>=2)
        assert b==(len(set(p))>=3 and len(set(p[1::2]))>=2)
    assert tuple(sorted(c.values()))==(4,4,4,75)
    print(c)
    totals=Counter()
    for p in partitions(n=4):
        feasible=works(p,(0,0,1,1))
        triples=all(len(set(p[:i]+p[i+2:]))>=3 for i in range(0,8,2))
        assert feasible==(triples and len(set(p))>=4
                          and min(len(set(p[::2])),len(set(p[1::2])))>=2)
        totals[feasible]+=1
    print(totals)
    assert totals=={True:1411,False:246}
