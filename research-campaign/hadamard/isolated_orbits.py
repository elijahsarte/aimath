"""OpenAI Codex. Count opposite signed graph completions after exceptional symmetries."""
from isolated_count import key,count,Counter,rowgroups,both,subgraphs,Fraction,factorial,prod,pairs
from isolated_filter import domain,test,transpose,shifts,feasible
from itertools import permutations
from functools import lru_cache

@lru_cache(None)
def preserving(c):
    return tuple(p for p in permutations(range(5)) if tuple(c[i] for i in p)==c)

def rename(B,sign,p):
    e={pair:x for pair,x in zip(pairs,B)}
    return (tuple(e[tuple(sorted((p[a],p[b])))]for a,b in pairs),tuple(sign[i]for i in p))

def summary(keys):
    seen=set()
    types=positive=labeled=0
    weight=Fraction(0)
    for c,B,sign,ordinary in keys:
        images=[rename(B,sign,p)for p in preserving(c)]
        b,s=min(images)
        canonical=c,b,s,ordinary
        if canonical in seen:continue
        seen.add(canonical)
        n=count(*canonical)
        if not n:continue
        positive+=1
        labeled+=n
        group=images.count((b,s))*prod(factorial(i)for i in Counter(ordinary).values())
        weight+=Fraction(n,group)
    return len(seen),positive,labeled,weight

def collect():
    tests=set()
    for i,exc,ordinary,duals,labels,k in rowgroups():
        if i==14:
            assert exc[3]==(1,0)
            tests.update((exc,ordinary,d,e) for d in duals for e in subgraphs(labels,k))
    original=set()
    live=set()
    for exc,ordinary,d,A in sorted(tests):
        c,_=d
        for X,cols,B,rows in both(exc,ordinary,d,A):
            z=key(c,B,X,cols)
            original.add(z)
            if z in live:continue
            if not test(exc,c,B,X,cols):continue
            Y=transpose(exc,c,X)
            if not test(c,exc,A,Y,rows):continue
            if feasible(domain(c,exc,A,Y,rows),domain(exc,c,B,X,cols),shifts(exc,c,X,A,B)):
                live.add(z)
    return original,live

def run():
    original,live=collect()
    print(len(original),summary(original))
    print(len(live),summary(live))

if __name__=='__main__':run()
