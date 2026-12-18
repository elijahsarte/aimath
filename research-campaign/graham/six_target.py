"""OpenAI Codex. Necessary target holes in the last seven-token prism pattern."""
from itertools import combinations,product
from collections import Counter

arcs=tuple((i,j) for i in range(3) for j in range(3) if i!=j)

def labels(p=(),n=6):
    if len(p)==6:
        yield dict(zip(arcs,p)),n
        return
    i,j=arcs[len(p)]
    for y in (j,*range(6,n+1)):
        if len(p)%2 and y==p[-1]:
            continue
        yield from labels(p+(y,),max(n,y+1))

def survives(h,holes):
    for j in range(3):
        paths=[(i,h[i,j]) for i in range(3) if i!=j]
        if j+3 not in holes:
            if j not in holes or any(y not in holes for i,y in paths):
                return False
        else:
            live={y for i,y in paths if i not in holes and y not in holes}
            if len(live | ({j} - holes))>=2:
                return False
    return True

def check():
    stats=Counter()
    total=0
    for h,n in labels():
        for k in range(5):
            for mask in combinations(range(n),k):
                total+=1
                s=set(mask)
                if survives(h,s):
                    stats[k,len(s&{0,1,2}),len(s&{3,4,5})]+=1
    assert total==129410 and sum(stats.values())==882
    assert all(k>=3 and x+g>=3 for k,x,g in stats)
    assert sum(v for (k,x,g),v in stats.items() if k==3)==29
    print(total,sorted(stats.items()))

if __name__=='__main__':
    assert __debug__
    check()
