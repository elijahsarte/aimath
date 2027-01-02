"""OpenAI Codex. Vertex spectral measures with separate contact polynomials."""
from triangle_wedge_set import inputs,options,contents,json,Q,allowance,solve,inverse,tests,refined,cache,Counter
from triangle_rank import goal,log_bounds,polynomial,tr,product,M
from math import ceil,comb

unit=10**12
nodes=[(-21,11),(-28,16),(-19,23),(-33,20),(-26,24),(-21,26),
       (-18,22),(-37,22),(-32,25),(-28,31),(-25,32),(-12,14),(-27,19)]

@cache
def coefficients():
    old=tr.a,tr.b
    out=[]
    try:
        for i,j in nodes:
            tr.a,tr.b=Q(i,100),Q(j,100)
            corners=[polynomial(*a,M) for a in product(*(log_bounds(1+x) for x in (tr.a,tr.b,M)))]
            out.append(tuple(ceil(unit*max(v)) for v in zip(*corners)))
    finally:
        tr.a,tr.b=old
    return out

@cache
def price(d,h,t,mu):
    if d==0:return 0
    vals=[]
    for a,b,c,f,g in coefficients():
        if 2*g<=-1296*mu or d<=1:
            vals.append(1296*a+36*d*c+12*t*f+(d*d-d+h)*g)
    return (min(vals)+1295)//1296

@cache
def cap(d,h,lam,mu):
    return max(price(d,h,t,mu)-t*lam for t in range(comb(d,2)+1))

@cache
def exp_lower(hi):
    a=goal-hi/Q(unit)+2*log_bounds(Q(2))[0]
    assert 0<a<1
    z=a.numerator*unit//a.denominator
    val=unit
    for j in range(14,0,-1):val=unit+val*z//(unit*j)
    return Q(val,4*unit)

def threshold(K,row,F):
    budget=[]
    dh=[(len(v),sum(K[j][1] for j in v))for v in row]
    for la,mu in ((3430,260),(3480,260),(3520,260),(3480,294),(3430,315)):
        la*=10**6
        mu*=10**6
        budget.append(sum(cap(d,h,la,mu)for d,h in dh)+15*la-4*F*mu)
    return exp_lower(min(budget))
def check(i):
    r,K,b,vs=list(inputs(30))[i]
    m=[x[0] for x in K]
    S=sum(n*d*d for n,d,*_ in K)
    types=[j for j,n in enumerate(m) for _ in range(n)]
    counts=Counter()
    for idx,L,rows in json.loads(contents(30)):
        if idx!=i or not tuple(options(r,K,vs,L,30)):continue
        U=[[24*m[j]*(j==k)+4*w for k,w in enumerate(a)] for j,a in enumerate(L)]
        q,s=solve(U,m)
        V,d=inverse(U)
        delta=Q(s-sum(x*y for x,y in zip(q,m)),s)
        for row in rows:
            assert len(row)==23 and all(len(a)==K[t][1] for t,a in zip(types,row))
            F=refined(K,types,row)
            e=[s-24*q[t]-4*sum(q[w] for w in a) for t,a in zip(types,row)]
            B=sum(x*x for x in e)
            g,bound,improve=tests(U,row,types,e)
            cost=sum(x*y*z for x,a in zip(g,V) for y,z in zip(g,a))
            H=(24*B+2*(bound-improve))*d-cost
            assert cost>=0 and improve>=0 and H>=8*B*d
            top=delta-Q(B*B*d,s*s*H) if B else delta
            top=min(top,delta-Q(B,38*s*s))
            counts['all']+=1
            counts['old']+=int(top<=allowance(S,F))
            counts['new']+=int(top<=max(allowance(S,F),threshold(K,row,F)))
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    assert counts['old']=={9:1911,14:3806}[i]
    assert counts['new']=={9:2846,14:3862}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):check(i)
