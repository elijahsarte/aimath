"""OpenAI Codex. Saturated port assignments at six, seven and eight colors."""
from itertools import combinations
from seven_ports import graphs,color
from collections import Counter

def distributions(k):
    def rec(p,left):
        if len(p)==6:
            yield p+(left,)
        else:
            for i in range(left+1):
                yield from rec(p+(i,),left-i)
    return list(rec((),k))

def test(k,reps):
    ports=distributions(k)
    ranks=Counter()
    for g in reps:
        if len(g)>3*k:continue
        deg=tuple(sum(i in e for e in g) for i in range(7))
        missing=[e for e in combinations(range(7),2) if e not in g]
        constraints=[]
        for n in range(2,7):
            for s in combinations(range(7),n):
                gap=k*(n//2)-sum(i in s and j in s for i,j in g)
                assert gap>=0
                if n%2==0 and gap<=k:constraints.append((s,gap))
        for p in ports:
            if any(a+b>k for a,b in zip(p,deg)):continue
            tight=[]
            for s,gap in constraints:
                used=sum(p[i] for i in s)
                if used>gap:break
                if used==gap:tight.append(s)
            else:
                ranks['feasible']+=1
                if len(g)<3*k and any(deg[i]+p[i]<k and deg[j]+p[j]<k and
                        all(i not in s or j not in s for s in tight) for i,j in missing):continue
                color(g,p,k)
                ranks['maximal']+=1
                ranks[len(g)]+=1
    print(k,ranks,flush=True)
    return ranks

if __name__=='__main__':
    assert __debug__
    reps=list(graphs())
    for k in (6,7,8):
        r=test(k,reps)
        if k in (6,7,8):
            assert (r["feasible"],r["maximal"])=={6:(555380,359),7:(1332480,354),8:(2652648,901)}[k]
