"""OpenAI Codex. Upper spectral endpoints from the neighbor-type support operator."""
from triangle_wedge_set import inputs,options,contents,json,Q,allowance,solve,inverse,tests,refined,cache,Counter
from triangle_rank import goal,log_bounds,polynomial,tr,product

def endpoint(types,row):
    eligible=[]
    w=[49 if len(a)==4 else 40 for a in row]
    for i,(t,a) in enumerate(zip(types,row,strict=True)):
        choices=[]
        for c,m in Counter(a).items():
            sites=[j for j,(z,b) in enumerate(zip(types,row)) if j!=i and z==c and t in b]
            assert len(sites)>=m
            choices.append((sites,m))
        eligible.append(choices)
    top=115
    for _ in range(5):
        v=[sum(sum(sorted((w[j] for j in sites),reverse=True)[:m])
               for sites,m in choices) for choices in eligible]
        k=max((100*a+3*b-1)//(3*b) for a,b in zip(v,w))
        if k<top:
            assert all(b>0 and 100*a<=3*k*b for a,b in zip(v,w))
            top=k
        w=[a+2*b for a,b in zip(v,w)]
    assert 0<top<=115
    return top

@cache
def coefficients(k):
    old=tr.a,tr.b
    top=Q(k,200)
    tr.a,tr.b=Q(-27,100),Q(19,100)
    try:
        assert tr.a<tr.b<top
        return tuple(polynomial(*a,top) for a in product(*(log_bounds(1+x) for x in (tr.a,tr.b,top))))
    finally:
        tr.a,tr.b=old

@cache
def threshold(S,F,k):
    upper=max(c[0]*23+c[2]*Q(60,36)+c[3]*Q(5,36)+c[4]*Q(2*S-60+8*F,1296) for c in coefficients(k))
    a=goal-upper+2*log_bounds(Q(2))[0]
    assert 0<a<1
    val=Q(1)
    for j in range(20,0,-1):
        val=1+val*a/j
    return val/4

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
            k=endpoint(types,row)
            counts[k]+=1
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
            # Compare each allowance to the small rational on its own.
            hit=top<=threshold(S,F,k)
            counts['new']+=int(hit or top<=allowance(S,F))
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    assert counts['old']=={9:1911,14:3806}[i]
    assert counts['new']=={9:3804,14:3851}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):check(i)
