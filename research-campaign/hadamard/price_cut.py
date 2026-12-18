"""OpenAI Codex. Exact cut bound and residual objective via a five-stub frontier."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def capacity(c):
    possible=[(i,j)for i,j in combinations(range(len(c)),2)if max(c[i],c[j])<3]
    inside=sum(z*(z-1)//2 for z in c)
    best=inside
    for mask in range(1<<len(possible)):
        u=list(c)
        score=inside
        for i,j in (e for k,e in enumerate(possible)if mask>>k&1):
            u[i]+=1
            u[j]+=1
            if max(u[i],u[j])>3:break
            score+=c[i]*c[j]
        else:best=max(best,score)
    return best

def verify_cut():
    caps={c:capacity(c) for m in range(2,7)
          for c in combinations_with_replacement((1,2,3),m) if sum(c)==6}
    assert 2*max(caps.values())<15
    return caps

def solve(q,d,limit=5):
    assert list(q)==sorted(q) and len(q)==len(d) and max(d)<=3
    # Repeated index is one remaining stub. Use at most one from each per step.
    states={():0}
    for j,(x,t) in enumerate(zip(q,d)):
        nxt={}
        for state,cost in states.items():
            sites=sorted(set(state))
            for n in range(min(t,len(sites))+1):
                if len(state)+t-2*n>limit:continue
                for pick in combinations(sites,n):
                    u=list(state)
                    for i in pick:u.remove(i)
                    k=tuple(u)+(j,)*(t-n)
                    if max(Counter(k).values(),default=0)>len(q)-j-1:continue
                    z=cost+sum((x-q[i])**2 for i in pick)
                    if k not in nxt or z<nxt[k]:nxt[k]=z
        states=nxt
    return states.get(())

def verify():
    print('six-edge capacities',verify_cut())
    rows=graphs=0
    for n in range(2,7):
        edges=list(combinations(range(n),2))
        q1=[i*i for i in range(n)]
        q2=[(i+2)//3 for i in range(n)]
        prices={}
        for mask in range(1<<len(edges)):
            d=[0]*n
            active=[]
            for k,(i,j) in enumerate(edges):
                if mask>>k&1:
                    d[i]+=1
                    d[j]+=1
                    if max(d)>3:break
                    active.append((i,j))
            else:
                graphs+=1
                for q in (q1,q2):
                    cost=sum((q[i]-q[j])**2 for i,j in active)
                    key=tuple(q),tuple(d)
                    prices[key]=min(cost,prices.get(key,cost))
        for (q,d),price in prices.items():
            assert solve(q,d)==price
            rows+=1
    print('PASS',graphs,rows)
if __name__=='__main__':
    assert __debug__
    verify()
