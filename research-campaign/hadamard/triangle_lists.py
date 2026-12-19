"""OpenAI Codex. Combine list wedge counts and forced Rayleigh loss."""
from triangle_ray import bound,Q
from wedge34 import wedge
from price_shift import inputs,json,contents,options,Counter
from functools import cache
from itertools import combinations
from math import comb,ceil

def cutoff(K,L,t):
    # Unnormalized quotient on type indicators.
    m=[[(24-t)*a[0]*(i==j)-a[0]*b[0]+4*L[i][j]
        for j,b in enumerate(K)] for i,a in enumerate(K)]
    for i in range(len(m)):
        if m[i][i]<=0:return True
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                m[j][k]-=m[i][k]*m[j][i]/m[i][i]
    return False

@cache
def estimate(K,L):
    S=sum(n*d*d for n,d,*_ in K)
    P=sum(x*K[i][1]*K[j][1] for i,row in enumerate(L) for j,x in enumerate(row))
    lo,hi=0,11500
    assert cutoff(K,L,Q(hi,1000))
    while hi-lo>1:
        m=(lo+hi)//2
        if cutoff(K,L,Q(m,1000)):hi=m
        else:lo=m
    t=Q(hi,1000)
    a,b=Q(-28,100),Q(19,100)
    base=bound(S,P,t,0,a,b)
    # Each four-cycle costs at least .128 in triangle units at these nodes.
    import triangle34 as tr
    from itertools import product
    old=tr.a,tr.b
    try:
        tr.a,tr.b=a,b
        for args in product(*(tr.log_bounds(1+y) for y in (a,b,tr.M))):
            c=tr.polynomial(*args,tr.M)
            assert -36*2048*c[4]/(24**4*c[3])>Q(128,1000)
    finally:
        tr.a,tr.b=old
    return P,hi,base

def four_lower(K,types,row):
    wedges=Counter(tuple(sorted(pair)) for r in row for pair in combinations(r,2))
    q=0
    for (i,j),count in wedges.items():
        capacity=K[i][0]*K[j][0] if i!=j else comb(K[i][0],2)
        if not capacity:return None
        a,b=divmod(count,capacity)
        q+=capacity*comb(a,2)+a*b
    return (q+1)//2

def test():
    data=list(inputs(30))
    stats=Counter()
    for idx,L,rows in json.loads(contents(30)):
        if idx not in (9,14):continue
        r,K,b,vs=data[idx]
        if not tuple(options(r,K,vs,L,30)):continue
        types=[i for i,a in enumerate(K) for _ in range(a[0])]
        assert len(types)==23 and sum(x[0]*x[1] for x in K)==60
        P,t,base=estimate(K,tuple(map(tuple,L)))
        assert base>4
        for row in rows:
            assert len(row)==23 and all(len(a)==K[i][1] for a,i in zip(row,types))
            assert [[sum(a.count(j) for a,z in zip(row,types) if z==i)
                     for j in range(len(K))] for i in range(len(K))]==L
            w=wedge(types,row)
            stats[idx,'all']+=1
            stats[idx,'wedge',w]+=1
            lower=four_lower(K,types,row)
            if lower is None:
                stats[idx,'impossible']+=1
                continue
            goal=ceil(base+Q(128,1000)*lower)
            stats[idx,'minimum',goal]+=1
            if w<goal:stats[idx,'out']+=1
    print(stats,flush=True)
    for idx,total,five in ((9,16540,16362),(14,3871,73)):
        assert stats[idx,'all']==total
        assert stats[idx,'impossible']==stats[idx,'out']==0
        assert stats[idx,'minimum',5]==five and stats[idx,'minimum',6]==total-five
if __name__=='__main__':
    assert __debug__
    test()
