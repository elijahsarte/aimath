"""OpenAI Codex. Simultaneous current steps, with exact edge-stationarity gains."""
import price_currents as base
from price_currents import Q

def step(graph,r,u,t,c):
    lo,hi,L=base.valuations(graph,r,u,t,c)
    a=[sum(i in p for p in graph) for i in range(len(r))]
    D=[24-4*x for x in a]
    E=[24+4*x for x in a]
    alpha=Q(2,9)
    beta=[1-alpha*x for x in a]
    k=1-len(graph)*alpha**2/4-sum(x*x/y for x,y in zip(beta,D))
    ell=[alpha/4-beta[i]/D[i]-beta[j]/D[j] for i,j in graph]
    norm=sum(map(abs,ell))
    b=[x+c for x in r]
    z=r.copy()
    for (i,j),v,w in zip(graph,u,t,strict=True):
        b[i]+=w
        b[j]-=w
        z[i]-=v
        z[j]-=v
    gp=[v/2-2*(z[i]/D[i]+z[j]/D[j])+2*L*h/k
        for (i,j),v,h in zip(graph,u,ell)]
    H=[Q(1,4)+Q(a[i],D[i])+Q(a[j],D[j])+abs(h)*norm/k
        for (i,j),h in zip(graph,ell)]
    gm=[2*(b[i]/E[i]-b[j]/E[j])-w/2 for (i,j),w in zip(graph,t)]
    gc=2*sum(x/y for x,y in zip(b,E))-2*c
    for (i,j),h in zip(graph,H):
        if a[i]==a[j]==3:
            assert h==Q(3,4)
    U=[v-g/(2*h) for v,g,h in zip(u,gp,H)]
    T=[w+2*g for w,g in zip(t,gm)]
    C=c+gc/2
    x,y,_=base.valuations(graph,r,U,T,C)
    hi-=sum(g*g/(4*h)for g,h in zip(gp,H))
    lo+=sum(g*g for g in gm)+gc*gc/4
    assert lo<=x<=y<=hi
    return lo,hi

def audit():
    rng=base.Random(2614)
    count=0
    for n in range(2,6):
        pairs=list(base.combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            graph=[e for k,e in enumerate(pairs)if mask>>k&1]
            r=[Q(rng.randrange(-7,8))for _ in range(n)]
            R=[[24*(i==j)-1+4*(tuple(sorted((i,j)))in graph) for j in range(n)] for i in range(n)]
            x=base.solve(R,r)
            value=sum(a*b for a,b in zip(r,x))
            c=sum(x)
            u=[4*(x[i]+x[j])-Q(2,9)*c for i,j in graph]
            t=[4*(x[i]-x[j])for i,j in graph]
            assert step(graph,r,u,t,c)==(value,value)
            rand=lambda: Q(rng.randrange(-200,201),101)
            U=[a+rand() for a in u]
            T=[a+rand() for a in t]
            C=c+rand()
            before,after,_=base.valuations(graph,r,U,T,C)
            lo,hi=step(graph,r,U,T,C)
            assert before<lo<=value<=hi<after
            count+=1
    print('PASS',count)

if __name__=='__main__':
    assert __debug__
    audit()
