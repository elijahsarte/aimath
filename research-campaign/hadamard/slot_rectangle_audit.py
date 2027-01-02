"""OpenAI Codex. Direct sign product oracle for the central rectangle."""
from itertools import product
from random import Random
from slot_rectangle import solve

def run():
    assert __debug__
    rng=Random(971)
    yes=no=0
    for trial in range(300):
        n=rng.randrange(2,6)
        choices=[]
        pool=range(23)
        for i in range(n):
            for tries in range(3000):
                m=sum(1<<x for x in rng.sample(pool,13))
                if all((m&z).bit_count() in (7,8) for z in choices):
                    choices.append(m)
                    break
            else:raise AssertionError
        h=[rng.randrange(1,9)for i in range(n)]
        traits=[tuple(rng.randrange(2)for j in range(3))for i in range(n)]
        def expected(masks):
            cost=0
            deg=[0]*n
            wants=[[0]*3 for i in range(n)]
            for i,m in enumerate(masks):
                for j,r in enumerate(masks[:i]):
                    dot=sum((2*(r>>q&1)-1)*(2*(m>>q&1)-1)for q in pool)
                    if dot==-1:continue
                    if dot!=3:return None
                    cost+=h[i]*h[j]
                    deg[i]+=1
                    deg[j]+=1
                    for a,b in ((i,j),(j,i)):
                        for k in range(3):wants[a][k]+=traits[b][k]
            return cost,deg,list(map(tuple,wants))
        total,degree,needs=expected(choices)
        rows=[]
        for i,m in enumerate(choices):
            opts=[(m,needs[i])]
            for _ in range(2):
                z=sum(1<<x for x in rng.sample(pool,13))
                opts.append((z,tuple(rng.randrange(degree[i]+1)for _ in range(3))))
            rows.append((degree[i],traits[i],tuple(sorted(opts)),h[i]))
        for attempt in range(3):
            if attempt==2:
                d,t,o,v=rows[0]
                rows[0]=d,t,tuple(p for p in o if p[0]!=choices[0]),v
            goal=total+int(attempt==1)
            exact=any(expected([m for m,w in sol])==(goal,degree,[w for m,w in sol])
                      for sol in product(*(r[2]for r in rows)))
            assert solve(tuple(sorted(rows)),goal)==exact
            yes+=exact
            no+=not exact
    print('PASS',yes,no)
if __name__=='__main__':run()
