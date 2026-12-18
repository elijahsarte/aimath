"""OpenAI Codex. Refine equal incidence columns in the two widest profiles."""
from functools import cache
from itertools import combinations
import fourteen_orbits as base
from prefix_orbits import specialize

def refine(ds,n,targets):
    assert ds in ((4,)*8,(3,)+(4,)*6) and len(ds)+n==14
    assert len(targets)==len(ds)
    # Process high bits first. A final degree-three low vertex may
    # only use a column with at most one previous incidence.
    @cache
    def choices(i,sizes,ties):
        return tuple(sub for sub in combinations(range(n),targets[i])
                     if all(sizes[j]<ds[i]-1 and
                            (j not in ties or j+1 in sub) for j in sub))

    def visit(i,cols):
        if i<0:
            yield cols
            return
        sizes=tuple(x.bit_count() for x in cols)
        if sum(min(i+1,3-x) for x in sizes)<sum(targets[:i+1]):
            return
        ties=tuple(j for j in range(n-1) if cols[j]==cols[j+1])
        for sub in choices(i,sizes,ties):
            row=list(cols)
            for j in sub:
                row[j]|=1<<i
            yield from visit(i-1,tuple(row))
    yield from visit(len(ds)-1,(0,)*n)

original=base.ordered_count
@cache
def ordered(ds,n,targets):
    return original(ds,n,targets)

def run(ds,ids):
    old=base.incidence,base.ordered_count
    try:
        base.incidence=refine
        base.ordered_count=ordered
        base.run(ds,ids,specialize)
    finally:
        base.incidence,base.ordered_count=old

if __name__=='__main__':
    import sys
    run(tuple(map(int,sys.argv[1])),list(map(int,sys.argv[2:])))
