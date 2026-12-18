"""OpenAI Codex. Two exact variational formulas on complete graphs."""
from price_resolvent_audit import combinations,Q,Random,solve

def valuations(graph,r,u,t,c):
    n=len(r)
    d=[0]*n
    z=r.copy()
    b=[x+c for x in r]
    for (i,j),a,v in zip(graph,u,t,strict=True):
        d[i]+=1
        d[j]+=1
        z[i]-=a
        z[j]-=a
        b[i]+=v
        b[j]-=v
    assert max(d)<=4
    alpha=Q(2,9)
    k=1-len(graph)*alpha**2/4
    L=alpha*sum(u)/4
    lo=-c*c-sum(x*x for x in t)/4
    hi=sum(x*x for x in u)/4
    for i,h in enumerate(d):
        beta=1-alpha*h
        k-=beta**2/(24-4*h)
        L+=beta*z[i]/(24-4*h)
        lo+=b[i]**2/(24+4*h)
        hi+=z[i]**2/(24-4*h)
    assert k>0
    return lo,hi+L**2/k,L

def test(graph,r,rng):
    n=len(r)
    R=[[24*(i==j)-1+4*(tuple(sorted((i,j)))in graph) for j in range(n)]for i in range(n)]
    x=solve(R,r)
    value=sum(a*b for a,b in zip(r,x))
    c=sum(x)
    u=[4*(x[i]+x[j])-Q(2,9)*c for i,j in graph]
    t=[4*(x[i]-x[j]) for i,j in graph]
    lo,hi,L=valuations(graph,r,u,t,c)
    assert lo==hi==value
    perturb=lambda: Q(rng.randrange(-20,21),17)
    t=[a+perturb() for a in t]
    u=[a+perturb() for a in u]
    lo,hi,L=valuations(graph,r,u,t,c+perturb())
    assert lo<=value<=hi
    d=[sum(i in e for e in graph) for i in range(n)]
    count=0
    for k,(i,j) in enumerate(graph):
        if d[i]==d[j]==3:
            count+=1
            u[k]+=Q(13,5)
    lo,hi,shift=valuations(graph,r,u,t,c)
    assert lo<=value<=hi and shift==L
    return count

def audit():
    rng=Random(2314)
    count=changes=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            graph=[e for k,e in enumerate(pairs)if mask>>k&1]
            r=[Q(rng.randrange(-7,8)) for _ in range(n)]
            changes+=test(graph,r,rng)
            count+=1
    for _ in range(10):
        graph=[]
        d=[0]*23
        pairs=list(combinations(range(23),2))
        rng.shuffle(pairs)
        for i,j in pairs:
            if max(d[i],d[j])<4:
                graph.append((i,j))
                d[i]+=1
                d[j]+=1
                if len(graph)==30:break
        assert len(graph)==30
        r=[Q(rng.choice((-5,-1,3,7))) for _ in range(23)]
        changes+=test(graph,r,rng)
        count+=1
    print('PASS',count,changes)

if __name__=='__main__':
    assert __debug__
    audit()
