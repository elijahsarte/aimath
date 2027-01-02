"""OpenAI Codex — walking both exceptional degree profiles."""
from walk28 import product,splits,links,solve,Counter
from joint_four import passed
from math import lcm

def refine(K,L):
    # The centered inverse chord uses the spectral interval on the Schur complement.
    maximum_degree=max(t[4] for t in K)
    assert maximum_degree<=5
    chord=24**2-(4*maximum_degree)**2
    sizes=tuple(t for t,*_ in K)
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,a in enumerate(sizes)] for i,t in enumerate(sizes)]
    rhs=[t*(4*u-1) for t,d,z,u,deg in K]
    x,N=solve(G,rhs)
    delta=23*N-sum(i*j for i,j in zip(x,rhs))
    scale=lcm(*sizes)
    ds=scale**2*delta*N
    hist=[]
    for i,(t,_,z,u,d) in enumerate(K):
        sigma=sum(a*b for a,b in zip(L[i],x))
        opts=[]
        for rows in splits(t,i,d,tuple(L[i]),sizes):
            f=tuple(4*(scale*sum(x[j] for j in row)-scale*sigma//t) for row in rows)
            opts.append((sum(y*y for y in f),rows,f))
        hist.append(opts)
    for vals in product(*hist):
        norm=sum(v[0] for v in vals)
        if not 12*ds<=norm<=36*ds:continue
        groups,bins=links(vals)
        env=[0,0]
        for (i,j),idx in bins.items():
            a=sorted(groups[k][2]for k in idx)
            b=sorted(groups[k][2]for k in bins[j,i])
            env[1]+=sum(p*q for p,q in zip(a,b))
            env[0]+=sum(p*q for p,q in zip(a,b[::-1]))
        if norm**2<=ds*(24*norm+4*env[1]) and chord*ds<=24*norm-4*env[0]:
            yield groups

def refinements(orders=(25,27)):
    seen=set()
    for m,r,K,L,w in passed():
        if m not in orders:continue
        if m==25:
            assert Counter(w)[4,1]==1 and all(d<4 or (d,u)==(4,1) for d,u in w)
            assert all(u in (-1,0,1) and (d-1-u)%2==0 for d,u in r)
            assert any(d==0 for d,u in w)
            assert all(u==-1 for d,u in w if d==0)
        key=str((K,L))
        if key in seen:continue
        seen.add(key)
        yield m,K,L,list(refine(K,L))

if __name__=='__main__':
    C=Counter()
    for m,K,L,t in refinements():
        C[m,'inputs']+=1
        C[m,'live']+=bool(t)
        C[m,'types']+=len(t)
    print(C)
    assert C=={(27,'types'):23722,(25,'types'):405,(27,'inputs'):152,(27,'live'):143,(25,'inputs'):25,(25,'live'):21}

def graphic(K,g):
    # Simple graph feasibility inequalities within each pair of types.
    for i in range(len(K)):
        for j in range(len(K)):
            a=sorted((r.count(j) for k,r,_ in g if k==i and j in r),reverse=True)
            if not a:continue
            b=a if i==j else [r.count(i) for k,r,_ in g if k==j and i in r]
            for t in range(1,max(b)+1):
                if sum(a[:t])>sum(min(t,x) for x in (b[t:] if i==j else b))+(t*(t-1) if i==j else 0):return False
    return True

def keys(K,g):
    U=sum(t*u for t,_,__,u,d in K)
    x2=dRd=0
    for k,r,_ in g:
        _,_,_,u,d=K[k]
        x2+=(23*u-U-d+4*sum(K[j][3] for j in r))**2
        dRd+=d*(24*d-50+4*sum(K[j][4] for j in r))
    return x2,dRd

def mutual():
    records={}
    for m,K,L,gs in refinements((25,)):
        if m!=25:continue
        for g in gs:
            if not graphic(K,g):continue
            a,b=keys(K,g)
            records.setdefault((a,b),[]).append((K,g))
    assert len(records)==26 and sum(map(len,records.values()))==389
    for (a,b),lst in records.items():
        if (b,a) in records:
            for K,g in lst:yield K,g,records[b,a]
