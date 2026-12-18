"""OpenAI Codex. Joint neighbor attributes on the two central sign domains."""
from functools import lru_cache
from itertools import combinations
from corner_transfer import adjacent

@lru_cache(16384)
def sums(attributes,degree,forced,eligible):
    need=degree-forced.bit_count()
    if need<0 or need>(eligible^forced).bit_count():return frozenset()
    fixed=[r for i,r in enumerate(attributes)if forced>>i&1]
    possible=[r for i,r in enumerate(attributes)if (eligible^forced)>>i&1]
    zero=(0,)*len(attributes[0])
    return frozenset(tuple(map(sum,zip(zero,*fixed,*choice)))
                     for choice in combinations(possible,need))

def transpose_demands(exc,X,A,head,dot,y,pins,rows,domains):
    # rows are already in the same order as the tails in domains.
    h=head+tuple(r[3]for r in rows)
    attr=tuple((v,)+tuple(m>>i&1 for i in range(5))for m,v,q in pins)
    wants=[]
    for (m,v,q),family in zip(pins,domains):
        fixed=tuple(s*(2*(m>>i&1)-1)for i,(s,d)in enumerate(exc))
        deg=2*m.bit_count()-3-q.bit_count()
        shift=dot-60-sum(a for k,a in enumerate(y)if q>>k&1)
        targets={}
        for z in family:
            column=fixed+tuple(2*(z>>k&1)-1 for k in range(len(rows)))
            total=shift+sum(a*b for a,b in zip(h,column,strict=True))
            margins=[]
            for i,((s,d),nbr)in enumerate(zip(exc,adjacent(A))):
                az=sum(fixed[l]for l in nbr)+sum(column[5+l]for l,r in enumerate(rows)if i in r[4])
                raw=deg+1+s*az-sum(x for k,x in enumerate(X[i])if q>>k&1)
                if raw%2 or not 0<=raw<=2*deg:break
                margins.append(raw//2)
            if len(margins)==5:targets[z]=(total,*margins)
        wants.append(targets)
    return attr,tuple(wants)
