"""OpenAI Codex. Weighted ordinary A projection against labeled enumeration."""
from random import Random
from itertools import combinations
from slot_paired_norm import weighted,goal,pairs

def run():
    assert __debug__
    rng=Random(643)
    yes=no=strict=0
    for trial in range(600):
        n=rng.randrange(3,7)
        bits=[tuple(rng.randrange(2)for j in range(2))for i in range(n)]
        h=[rng.randrange(1,11)for _ in range(n)]
        edges=list(combinations(range(n),2))
        deg=[0]*n
        selected=[]
        for i,j in rng.sample(edges,rng.randrange(len(edges)+1)):
            if deg[i]<3 and deg[j]<3:
                selected.append((i,j))
                deg[i]+=1
                deg[j]+=1
        def demands(e):
            m=[[0]*2 for _ in bits]
            for i,j in e:
                for l in range(2):
                    m[i][l]+=bits[j][l]
                    m[j][l]+=bits[i][l]
            return tuple(map(tuple,m))
        possible=set()
        def price(e):return sum(h[i]*h[j]for i,j in e)
        alternate=set()
        for e in combinations(edges,len(selected)):
            d=[0]*n
            for i,j in e:
                d[i]+=1
                d[j]+=1
            if d==deg:
                possible.add((demands(e),price(e)))
                alternate.add(price(e))
        want=demands(selected)
        data=tuple(sorted(zip(deg,bits,want,h)))
        for cost in {price(selected),price(selected)+1,rng.choice(sorted(alternate))}:
            result=weighted(data,cost)
            assert result==((want,cost)in possible)
            yes+=result
            no+=not result
            strict+=not result and cost in alternate
        head=tuple(rng.randrange(15)for i in range(5))
        H=head+tuple(h)
        A=tuple(rng.randrange(2)for i in pairs)
        extra=(head,60,tuple((0,z)for z in h),())
        T=24*sum(v*v for v in H)-sum(H)**2+8*(price(selected)+sum(a*head[i]*head[j]for (i,j),a in zip(pairs,A)))
        assert goal(extra,A,T)==price(selected) and goal(extra,A,T+1) is None
    assert strict>0
    from slot_joint import joint
    exc=((-1,2),(-1,2),(-1,4),(1,0),(1,2))
    c=((-1,2),(-1,2),(-1,4),(1,0),(1,0))
    X=tuple((s,)*5 for s,d in exc)
    A=(0,)*10
    extra=((2,2,0,0,0),60,((1,2),(1,2),(0,1),(0,1)),())
    masks=(24,)*4
    demand=((0,0),)*3+((2,6),)*2
    base=(2,0,0,0,0)
    D=((0,0,0,2,2),)+((0,)*5,)*4
    args=exc,base,base,extra,masks,D,demand,None,(c,X)
    assert joint(*args)
    for p in range(15):
        assert joint(*args,p)==(p==9)
    print('PASS',yes,no,strict,15)
if __name__=='__main__':run()
