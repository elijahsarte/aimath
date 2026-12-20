"""OpenAI Codex. Combine vertexwise log prices and per-list upper bounds."""
from triangle_vertex import (inputs,options,contents,json,Q,allowance,solve,inverse,tests,refined,
                             cache,Counter,log_bounds,polynomial,tr,product,unit,nodes,ceil,comb,
                             exp_lower,threshold)
from triangle_endpoint import endpoint,threshold as global_bound

@cache
def coefficients(k):
    old=tr.a,tr.b
    out=[]
    try:
        top=Q(k,200)
        for i,j in nodes:
            tr.a,tr.b=Q(i,100),Q(j,100)
            assert tr.a<tr.b<top
            corners=[polynomial(*a,top) for a in product(*(log_bounds(1+x) for x in (tr.a,tr.b,top)))]
            out.append(tuple(ceil(unit*max(v)) for v in zip(*corners)))
    finally:
        tr.a,tr.b=old
    return out

@cache
def price(d,h,t,mu,k):
    if d==0:return 0
    vals=[]
    for a,b,c,f,g in coefficients(k):
        if 2*g<=-1296*mu or d<=1:
            vals.append(1296*a+36*d*c+12*t*f+(d*d-d+h)*g)
    return (min(vals)+1295)//1296

@cache
def cap(d,h,lam,mu,k):
    return max(price(d,h,t,mu,k)-t*lam for t in range(comb(d,2)+1))

def local(K,row,F,k):
    budget=[]
    dh=[(len(v),sum(K[j][1] for j in v))for v in row]
    for la,mu in ((3430,260),(3480,260),(3520,260),(3480,294),(3430,315),
                  (3380,275),(3410,290),(3450,310),(3450,270)):
        la*=10**6
        mu*=10**6
        budget.append(sum(cap(d,h,la,mu,k)for d,h in dh)+15*la-4*F*mu)
    return exp_lower(min(budget))

def check(i, adaptive=None):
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
            k=endpoint(types,row)
            prev=top<=allowance(S,F)
            by_type=top<=global_bound(S,F,k)
            by_vertex=top<=threshold(K,row,F)
            together=top<=local(K,row,F,k)
            counts['endpoint']+=int(prev or by_type)
            counts['vertex']+=int(prev or by_vertex)
            counts['union']+=int(prev or by_vertex or by_type)
            base=prev or by_vertex or by_type or together
            counts['new']+=int(base)
            if adaptive:
                hit=top<=adaptive(K,row,F,k)
                counts['adaptive']+=int(hit)
                counts['combined']+=int(base or hit)
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    assert counts['old']=={9:1911,14:3806}[i]
    assert counts['endpoint']=={9:3804,14:3851}[i]
    assert counts['vertex']=={9:2846,14:3862}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):check(i)
