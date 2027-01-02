"""OpenAI Codex. Remove type components and require distinct residual neighbors."""
from triangle_rank import inputs,options,contents,json,Counter,four_lower,Q,allowance,solve,lcm

def inverse(U):
    columns=[solve(U,[int(t==i) for i in range(len(U))]) for t in range(len(U))]
    s=lcm(*(d for z,d in columns))
    return [[x*(s//d) for x in z] for z,d in columns],s

def tests(U,row,types,e):
    h=len(U)
    stubs=[[[] for _ in U] for _ in U]
    g=[0]*h
    for i,(t,a,x) in enumerate(zip(types,row,e,strict=True)):
        g[t]+=24*x
        for w in a:
            stubs[t][w].append(i)
            g[w]+=4*x
    bound=0
    improve=0
    for i in range(h):
        for j in range(i,h):
            v,w=stubs[i][j],stubs[j][i]
            if not v:continue
            assert len(v)==len(w)
            a=sorted(e[k] for k in v)
            b=sorted(e[k] for k in w)
            gap=sum((x-y)**2 for x,y in zip(a,b))
            cost=sum(x*x for x in a)+sum(y*y for y in b)
            def local(v,w):
                W=set(w)
                d=0
                for t,m in Counter(v).items():
                    z=sorted((e[t]-e[x])**2 for x in W if x!=t)
                    assert m<=len(z)
                    d+=sum(z[:m])
                return d
            better=max(gap,local(v,w),local(w,v))
            scale=1 if i==j else 2
            bound+=scale*(cost-gap)
            improve+=scale*(better-gap)
    return g,bound,improve

def run(i):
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
            F=four_lower(K,types,row)
            assert F is not None
            cnt=allowance(S,F)
            e=[s-24*q[t]-4*sum(q[w] for w in a) for t,a in zip(types,row)]
            B=sum(x*x for x in e)
            g,bound,improve=tests(U,row,types,e)
            cost=sum(x*y*z for x,a in zip(g,V) for y,z in zip(g,a))
            assert cost>=0 and improve>=0
            P=(24*B+2*bound)*d
            counts['all']+=1
            for label,H in [('base',P),('local',P-2*improve*d),('project',P-cost),('both',P-cost-2*improve*d)]:
                assert H>=8*B*d
                top=delta-Q(B*B*d,s*s*H) if B else delta
                counts[label]+=int(min(delta-Q(B,38*s*s),top)<=cnt)
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    assert counts['base']=={9:651,14:3804}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):run(i)
