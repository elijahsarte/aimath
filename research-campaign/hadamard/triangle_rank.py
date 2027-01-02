"""OpenAI Codex. Separate the rank-one term and sort residuals in each type pair."""
from triangle_lists import inputs,options,contents,json,Counter,four_lower,Q,cache
from triangle34 import goal,log_bounds,polynomial,M
import triangle34 as tr
from itertools import product
from math import lcm

def solve(M,v):
    H=[[Q(w) for w in a]+[Q(b)] for a,b in zip(M,v)]
    for i in range(len(H)):
        assert H[i][i]>0
        H[i]=[x/H[i][i] for x in H[i]]
        for j,row in enumerate(H):
            if i!=j:H[j]=[x-b*row[i] for x,b in zip(row,H[i])]
    q=[row[-1] for row in H]
    s=lcm(*(x.denominator for x in q))
    z=[int(s*x) for x in q]
    assert all(sum(x*y for x,y in zip(w,z))==s*b for w,b in zip(M,v))
    return z,s

def constants():
    old=tr.a,tr.b
    tr.a,tr.b=Q(-27,100),Q(19,100)
    try:
        return tuple(polynomial(*a,M) for a in product(*(log_bounds(1+x) for x in (tr.a,tr.b,M))))
    finally:
        tr.a,tr.b=old

@cache
def allowance(S,F):
    # Largest admissible 1-alpha upper bound still excluding T<=5.
    upper=max(c[0]*23+c[2]*Q(60,36)+c[3]*Q(5,36)+c[4]*Q(2*S-60+8*F,1296) for c in constants())
    # exp(goal-upper) > truncated positive Taylor series divided by four.
    a=goal-upper+2*log_bounds(Q(2))[0]
    assert 0<a<1
    val=Q(1)
    for j in range(20,0,-1):
        val=1+val*a/j
    return val/4

def rank(i):
    r,K,b,vs=list(inputs(30))[i]
    m=[x[0] for x in K]
    S=sum(n*d*d for n,d,*_ in K)
    assert S=={9:174,14:178}[i]
    types=[j for j,n in enumerate(m) for _ in range(n)]
    h=len(m)
    counts=Counter()
    for idx,L,rows in json.loads(contents(30)):
        if idx!=i or not tuple(options(r,K,vs,L,30)):continue
        U=[[24*m[j]*(j==k)+4*w for k,w in enumerate(a)] for j,a in enumerate(L)]
        q,s=solve(U,m)
        delta=Q(s-sum(x*y for x,y in zip(q,m)),s)
        for row in rows:
            assert len(row)==23 and all(len(a)==K[t][1] for t,a in zip(types,row))
            F=four_lower(K,types,row)
            assert F is not None
            residual=[s-24*q[t]-4*sum(q[w] for w in a) for t,a in zip(types,row)]
            B=sum(x*x for x in residual)
            stubs=[[[] for _ in K] for _ in K]
            for t,a,x in zip(types,row,residual):
                for w in a:stubs[t][w].append(x)
            assert [[len(z)for z in a]for a in stubs]==L
            for a in stubs:
                for z in a:z.sort()
            E=sum(sum(x*y for x,y in zip(stubs[j][k],stubs[k][j],strict=True))
                  for j in range(h)for k in range(h))
            P=24*B+4*E
            assert P>=8*B
            new=delta-Q(B*B,s*s*P) if B else delta
            old=delta-Q(B,38*s*s)
            cnt=allowance(S,F)
            counts['all']+=1
            counts['type']+=int(delta<=cnt)
            counts['norm']+=int(old<=cnt)
            counts['sort']+=int(min(old,new)<=cnt)
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):rank(i)
