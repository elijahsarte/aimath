"""OpenAI Codex. Check explicit core augmentations, with parallel edges."""
from collections import Counter
from itertools import combinations
from math import comb
from dense_apex import check

def audit(n,p,edges):
    V=set(range(n))
    Z={i for i in V if not p[i]}
    if not Z:
        assert set(p)=={1}
        return 'cyclic'
    holes=set(combinations(range(n),2))-edges
    marks=[]
    for i in sorted(V-Z):
        ends=[j for j in V-{i} if tuple(sorted((i,j))) in holes]
        ends.sort(key=lambda j:(p[i]+p[j]!=n,j))
        assert len(ends)>=p[i]-1
        marks.extend((i,j) for j in ends[:p[i]-1])
    assert len(marks)==len(Z)
    kept={tuple(sorted(e)) for e in marks}
    inserts=[]
    common=[w for w in Z if all(w in e for e in kept)]
    if common:
        w,=common
        a,b=min(e for e in holes if w not in e)
        kept.add((a,b))
        A={i for i in V if p[i]>=2}|{w,a,b}
        for i in (a,b):
            inserts.extend([(w,i)]*(1+(i in Z)))
        kind='star'+str(len(inserts))
    else:
        W=sorted(i for i in Z if sum(i in e for e in kept)>=2)
        A=(V-Z)|set(W)
        count=sum(i in A and j in A for i,j in kept)-(n-len(A))
        kind='plain'
        if count>0:
            if len(W)==1:
                target=next(j for i,j in marks if j not in Z)
                inserts=[(W[0],target)]
                kind='lone'
            else:
                assert 2<=len(W) and count<=len(W)
                inserts=list(zip(W,W[1:]+W[:1]))[:count]
                kind='cycle'
    B=V-A
    h,r=len(A),len(B)
    C=sum(p[i] for i in B)
    D=sum((i in B)!=(j in B) for i,j in kept)
    assert all(p[i]<=1 and sum(i in e for e in kept)<=1 for i in B)
    assert all(i in A or j in A for i,j in kept)
    assert not C*D and r>=1
    assert kept<=holes and all(any(i not in e for e in kept) for i in Z)
    assert all(p[i]+p[j]<n or (i,j) in kept for i,j in combinations(V,2))
    for v,u in inserts:
        assert v in Z and v in A and u in A and v!=u
        assert D+sum(v in e for e in inserts)<2*r
    for i in V:
        assert n-1+p[i]-sum(i in e for e in kept)+sum(i in e for e in inserts)<=n
    F=len(kept)-D-len(inserts)
    assert 0<=F<=r-C
    e=comb(h,2)+n-C-F
    assert h+1-2*(e//n)<=r
    delta=n*(h+1)-2*e-(h*r-D+C)
    assert 0<=delta==2*F+C+D-r<=r-C+D
    assert n*r-(h*r-D+C)-delta>=2*comb(r,2)
    return kind

if __name__=='__main__':
    assert __debug__
    stats=Counter()
    def test(n,p,edges):
        stats[audit(n,p,edges)]+=1
    assert check(11,test)==Counter(partitions=56,graphs=15098)
    print(stats,flush=True)
    # Exercise all three exceptional insertion counts even if a generator
    # picked another system of marks on some of those same instances.
    for z in (1,2,3,4,5):
        p=[2]*z+[1]*(11-2*z)+[0]*z
        for i,j in combinations(range(10),2):
            holes={(v,10) for v in range(z)}|{(i,j)}
            test(11,p,set(combinations(range(11),2))-holes)
    print(stats)
    assert set(stats)=={'cyclic','star2','star3','star4','plain','lone','cycle'}
