"""OpenAI Codex. Labeled edge subsets testing simultaneous ordinary margins."""
from itertools import combinations
from random import Random
from slot_paired import complete,row,columns

def run():
    assert __debug__
    rng=Random(725)
    yes=no=strict=0
    for trial in range(1000):
        n=rng.randrange(3,7)
        bits=[tuple(rng.randrange(2)for j in range(3))for i in range(n)]
        edges=list(combinations(range(n),2))
        deg=[0]*n
        selected=[]
        for i,j in rng.sample(edges,rng.randrange(len(edges)+1)):
            if deg[i]<3 and deg[j]<3:
                selected.append((i,j))
                deg[i]+=1
                deg[j]+=1
        def demands(e):
            m=[[0]*3 for _ in bits]
            for i,j in e:
                for l in range(3):
                    m[i][l]+=bits[j][l]
                    m[j][l]+=bits[i][l]
            return tuple(map(tuple,m))
        possible=set()
        for e in combinations(edges,len(selected)):
            d=[0]*n
            for i,j in e:
                d[i]+=1
                d[j]+=1
            if d==deg:possible.add(demands(e))
        want=list(map(list,demands(selected)))
        if trial%2:
            for l in range(3):
                alt=rng.choice(sorted(possible))
                for i in range(n):want[i][l]=alt[i][l]
        want=tuple(map(tuple,want))
        result=complete(tuple(sorted(zip(deg,bits,want))))
        assert result==(want in possible)
        yes+=result
        no+=not result
        strict+=trial%2 and not result
    assert strict>=20
    print('labeled',yes,no,strict)
    from slot_joint import joint
    exc=((-1,2),(-1,2),(-1,4),(1,0),(1,2))
    c=((-1,2),(-1,2),(-1,4),(1,0),(1,0))
    X=tuple((s,)*5 for s,d in exc)
    cols=columns(exc,c,X)
    assert row(exc,cols,3,6,19,(0,))==(2,(1,0,1),(1,1,1))
    assert row(exc,cols,3,7,19,(0,)) is None
    assert row(exc,cols,1,2,12,(0,))==(0,(0,1,0),(0,0,0))
    base=(0,)*5
    D=(base,)*5
    extra=(((0,1),)*4,())
    for masks in ((24,)*4,(24,24,24,12)):
        demand=tuple((0,sum(m>>j&1 for m in masks))for j in range(5))
        args=exc,base,base,extra,masks,D,demand
        assert joint(*args)
        assert joint(*args,paired=(c,X))==(masks[-1]==24)
    print('joint',2)
if __name__=='__main__':run()
