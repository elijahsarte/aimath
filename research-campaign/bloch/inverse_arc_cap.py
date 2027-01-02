"""OpenAI Codex. Subdivide the imaginary-coordinate ranges on the sparse chain."""
from inverse_bisect import Q,CHAIN,FILE,json,price_grid,comparisons,test
from section_derivative_disk import cap

LEVEL=Q('.4498')
OFFSET=Q('.019')


def refine(points,count=8):
    assert __debug__ and count>0 and len(points)==24
    old=comparisons(points)
    out=[]
    for i,(c,w,y) in enumerate(old):
        a,b=sorted((y,old[(i+1)%len(old)][2]))
        grid=[a+(b-a)*j/count for j in range(count+1)]
        assert grid[0]==a<b==grid[-1]
        u=max(cap(v,t,Q(round(82+6*t),100)) for v,t in zip(grid,grid[1:]))
        out.append((min(c,u),w,y))
    return out


def replay():
    old=json.loads(FILE.with_name('inverse_reflow.json').read_text())
    records=old|json.loads(FILE.read_text())
    points=price_grid(CHAIN,records)
    limits=refine(points)
    assert test(points,limits,LEVEL,LEVEL,OFFSET)
    assert not test(points,comparisons(points),LEVEL,LEVEL,OFFSET)
    count=sum(c<d for (c,_,_),(d,_,_) in zip(limits,comparisons(points),strict=True))
    print('shifted',LEVEL,OFFSET,len(points),count,flush=True)


if __name__=='__main__':
    replay()
