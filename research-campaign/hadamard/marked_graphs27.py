"""OpenAI Codex. Graph completion with all isolate demands."""
from all_masks27 import residual,feasible
from shape_four import solve
from graphs28 import reduce
from math import isqrt
from itertools import combinations


def graphs(rows):
    E=[[]for _ in rows]
    def recurse(active):
        if not active:
            yield [tuple(sorted(a))for a in E]
            return
        def estimate(j):
            i,s,r,want=active[j]
            return (sum(1 for k,(l,m,h,v) in active.items()
                        if k!=j and i in h and l in r and residual(v,s,len(h))
                        and residual(want,m,len(r)))-len(r),-len(r))
        j=min(active,key=estimate)
        i,s,r,want=active[j]
        pools={}
        for k,y in active.items():
            l,m,h,v=y
            if k==j or i not in h or l not in r:continue
            need=residual(v,s,len(h))
            if need is None:continue
            t=h.index(i)
            pools.setdefault(l,[]).append((k,y,(l,m,h[:t]+h[t+1:],need)))
        order=sorted(r,key=lambda l:len(pools.get(l,())))
        nxt=active.copy()
        del nxt[j]
        def rec(t,need,start):
            if t==len(r):
                if feasible(tuple(sorted(nxt.values()))):
                    yield from recurse(nxt)
                return
            opts=pools.get(order[t],[])
            seen=set()
            for q in range(start,len(opts)):
                k,y,z=opts[q]
                desc=(y,tuple(E[k]))
                if desc in seen:continue
                seen.add(desc)
                w=residual(need,y[1],len(r)-t)
                if w is None:continue
                if z[2]:nxt[k]=z
                else:del nxt[k]
                E[k].append(j)
                E[j].append(k)
                yield from rec(t+1,w,q+1 if t+1<len(r)and order[t]==order[t+1]else 0)
                E[j].pop()
                E[k].pop()
                nxt[k]=y
        yield from rec(0,want,0)
    yield from recurse({j:x for j,x in enumerate(rows)if x[2]})


def step(rows,T):
    r=[4*(len(h)%2-1)-1 for i,s,h,w in rows]
    for E in graphs(rows):
        T['graphs']+=1
        H=[[23*(24*(i==j)-1+4*(j in E[i]))-x*y for j,y in enumerate(r[:i+1])] for i,x in enumerate(r)]
        if reduce(H,23,0):continue
        T['exact']+=1
        R=[[24*(i==j)-1+4*(j in E[i])for j in range(23)]for i in range(23)]
        x,N=solve(R,r)
        if sum(a*b for a,b in zip(x,r))==23*N and isqrt(N)**2==N:
            T['hits']+=1
            yield E


if __name__=='__main__':
    from all_masks27 import candidates
    g=[(0,(0,0),0)]*8+[(1,(),0)]*2
    total=0
    for rows in candidates(g,(8,2),[(4,1)],4):
        found=False
        for E in graphs(rows):
            found=True
            total+=1
            for i,(t,m,h,w) in enumerate(rows):
                assert len(E[i])==len(set(E[i]))==len(h) and i not in E[i]
                assert all(i in E[j]for j in E[i])
                assert tuple(sorted(rows[j][0] for j in E[i]))==h
                assert all(sum(rows[j][1]>>b&1 for j in E[i])==d for b,d in enumerate(w))
        assert found
    print(total)
