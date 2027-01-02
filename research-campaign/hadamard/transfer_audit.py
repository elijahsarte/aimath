"""OpenAI Codex. Independently cross-check the signed corner equations."""
from corner_transfer import powers,pick,codes,feasible,shifts,domains,adjacent
from itertools import combinations,product
from random import Random

def replay():
    rng=Random(20261217)
    counts=[0,0]
    for _ in range(120):
        masks=[rng.randrange(32)for i in range(18)]
        for flip in (0,31):
            for k,D in enumerate(pick(tuple(masks),flip)):
                direct={sum(codes[v^flip] for v in part) for part in combinations(masks,k)}
                assert D==sum(1<<j for j in direct)
    for _ in range(300):
        rs=[rng.sample(range(5**5),2)for i in range(5)]
        cs=[rng.sample(range(5**5),2)for i in range(5)]
        s=[[y//powers[j]%5-z//powers[i]%5 for j,(z,_)in enumerate(cs)]for i,(y,_)in enumerate(rs)]
        for bad in (0,1):
            if bad:s[rng.randrange(5)][rng.randrange(5)]+=1
            direct=any(all(r[i]//powers[j]%5-c[j]//powers[i]%5==s[i][j]for i in range(5)for j in range(5))
                       for r in product(*rs)for c in product(*cs))
            check=feasible([sum(1<<j for j in a)for a in rs],[sum(1<<j for j in a)for a in cs],s)
            assert direct==check
            counts[int(check)]+=1
    assert all(counts)
    for _ in range(100):
        E,F=[tuple(rng.randrange(2) for i in range(10)) for j in (0,1)]
        A,B=adjacent(E),adjacent(F)
        r,c=[tuple((s,rng.choice([2,4]) if len(nb)<=2 else 4)
                    for s,nb in zip((-1,-1,-1,1,1),graph))for graph in (A,B)]
        Z=[[rng.choice([-1,1]) for j in range(23)]for i in range(23)]
        X=tuple(tuple(s*z for z in row[:5])for (s,_),row in zip(r,Z))
        S=shifts(r,c,X,E,F)
        for i,(s,d) in enumerate(r):
            for j,(t,b)in enumerate(c):
                rows=tuple(range(5,5+d-len(A[i])))
                cols=tuple(range(5,5+b-len(B[j])))
                q=sum(s*t*Z[k][j]>0 for k in rows)
                p=sum(s*t*Z[i][k]>0 for k in cols)
                lhs=sum(Z[k][j]for k in A[i]+rows)-sum(Z[i][k]for k in B[j]+cols)
                assert 2*(q-p-S[i][j])==s*t*(lhs-t+s)
    print('PASS',1200,counts,2500)

if __name__=='__main__':replay()
