"""OpenAI Codex. Count completions modulo residual cell permutations exactly."""
from itertools import product
from math import factorial,prod
from isolated_burnside import fixed,parts
from cell_min import cache,best,size,collect

@cache
def orbits(c):
    weights=total=0
    group=prod(factorial(n) for n,d in c)
    for shapes in product(*(parts(n) for n,d in c)):
        nodes=tuple(sorted(((k,d,-1,0) for (n,d),(part,_) in zip(c,shapes)
                            for k in part),reverse=True))
        mult=prod(m for _,m in shapes)
        weights+=mult
        total+=mult*fixed(nodes)
    assert weights==group and total%group==0
    assert total//group<=best(c)[0]<=size(c)
    return total//group

def test(idx):
    counts=collect(idx,frequencies=True)
    total=sum(n*orbits(c) for c,n in counts.items())
    print('orbits',idx,total,fixed.cache_info(),flush=True)
    if idx==14:assert total==41412618328
    if idx==9:assert total==38444872890
    return total

if __name__=='__main__':
    assert __debug__
    for idx in (14,9):test(idx)
