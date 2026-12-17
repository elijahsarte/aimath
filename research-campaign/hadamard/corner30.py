"""OpenAI Codex. Fixed five-by-five corner constraints on both axes."""
from cross30 import inputs,contents,json,options,pairs,signs,product,combinations,Counter,lru_cache

def sides(profile):
    exc=tuple(sorted((u-1,d)for d,u in profile if u!=1))
    ords=tuple(sorted(d for d,u in profile if u==1))
    return exc,ords

@lru_cache(None)
def corners(r,c):
    def degree(s,d):
        h=s*(d-3*s-2)
        assert (5+h)%2==0 and 0<=5+h<=10
        return (5+h)//2
    need=[degree(*row)for row in r]
    count=[degree(*col)for col in c]
    if sum(need)!=sum(count):return ()
    result=[]
    def place(t,A):
        if t==5:
            assert not any(count)
            result.append(tuple(A))
            return
        for a in combinations(range(5),need[t]):
            if any(not count[j] for j in a):continue
            if any(j not in a and j+1 in a and c[j]==c[j+1]
                   and all(x[j]==x[j+1] for x in A)for j in range(4)):continue
            for j in a:count[j]-=1
            if max(count)<=4-t:
                place(t+1,A+[tuple((1 if j in a else -1)*c[j][0] for j in range(5))])
            for j in a:count[j]+=1
    place(0,[])
    return tuple(result)

def classes(r):
    return tuple((23+s*(4*s+3))//2 for s,d in r)

def residual(r,o,X,pair):
    pos=tuple(a-sum(z==1 for z in v) for a,v in zip(classes(r),X))
    adj=tuple(n-sum(x==y==1 for x,y in zip(X[i],X[j])) for n,(i,j)in zip(pair,pairs))
    if min(adj)<0:return
    if any(not (max(pos[i]+pos[j]-18,0)<=v<=min(pos[i],pos[j])) for (i,j),v in zip(pairs,adj)):return
    deg=Counter((b+3)//2 for b in o)
    assert sum(pos)==sum(v*n for v,n in deg.items())
    if sum(adj)!=sum(v*(v-1)//2*n for v,n in deg.items()):return
    k2,k3,k4,k5=(deg[t] for t in range(2,6))
    assert k2+k3+k4+k5==18
    dev=[2*pos[i]-sum(z for p,z in zip(pairs,adj)if i in p) for i in range(5)]
    if any(s>k2-k5*2 or s< -k4-2*k5 for s in dev):return
    return pos,adj,(k2,k3,k4,k5)

def test():
    data=list(inputs(30))
    stats=Counter()
    for i,L,rows in json.loads(contents(30)):
        if i not in (9,14):continue
        r,K,b,vs=data[i]
        exc,o=sides(r)
        assert len(exc)==5
        stats[i,'exc',exc,o]+=len(rows)
        duals=list(options(r,K,vs,L,30))
        for w in duals:
            dual,o=sides(w)
            stats[i,'options',dual,o]+=1
            assert len(dual)==5 and all(abs(t)==1 for t,d in dual)
            assert max(o)<=7
            stats[i,'corners',len(corners(exc,dual))]+=1
    print(stats)
if __name__=='__main__':test()
