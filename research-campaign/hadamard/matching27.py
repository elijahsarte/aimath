"""OpenAI Codex. Necessary type matrix for positive induced matching."""
from itertools import combinations
from functools import lru_cache


@lru_cache(maxsize=65536)
def choices(rows,h):
    # Positive neighbor type counts for one sign inside one type.
    if not rows or not h:return ((),)
    tail=choices(rows[1:],h)
    return tuple({tuple(sorted(a+b))for a in combinations(rows[0],h)for b in tail})


def symmetric(K,groups,a,z):
    k=len(K)
    pos=[[] for i in K]
    neg=[[] for i in K]
    for (i,r),n,m in zip(groups,a,z):
        pos[i].extend([r]*m)
        neg[i].extend([r]*(n-m))
    D=[[sum(r.count(j)for r in rs)for j in range(k)] for rs in pos]
    L=[[sum(r.count(j)for r in rs+neg[i])for j in range(k)] for i,rs in enumerate(pos)]
    options=[]
    for i,(_,_,_,u,d) in enumerate(K):
        h=(d-1-u)//2
        negative=set(choices(tuple(neg[i]),h))
        opts=[]
        for seq in choices(tuple(pos[i]),h):
            row=tuple(seq.count(j) for j in range(k))
            if row[i]%2:continue
            if any(row[j]>D[j][i] for j in range(k)):continue
            need=tuple(j for j in range(k) for _ in range(D[j][i]-row[j]))
            if need not in negative:continue
            for j,w in enumerate(row):
                if w>len(pos[i])*(len(pos[j])-(i==j)):break
                if D[i][j]-w>len(pos[i])*len(neg[j]):break
                if L[i][j]-D[i][j]-D[j][i]+w>len(neg[i])*(len(neg[j])-(i==j)):break
            else:opts.append(row)
        if not opts:return False
        options.append(opts)
    fixed={}
    def visit():
        if len(fixed)==k:return True
        i=min((j for j in range(k) if j not in fixed),key=lambda j:len(options[j]))
        for row in options[i]:
            if all(old[i]==row[j]for j,old in fixed.items()):
                fixed[i]=row
                if visit():return True
                del fixed[i]
        return False
    return visit()


def small():
    from collections import Counter
    n=5
    edges=list(combinations(range(n),2))
    total=0
    for mask in range(1<<len(edges)):
        adj=[[] for _ in range(n)]
        for l,(i,j) in enumerate(edges):
            if mask>>l&1:
                adj[i].append(j)
                adj[j].append(i)
        degrees=sorted(set(map(len,adj)))
        cls=[degrees.index(len(a)) for a in adj]
        K=[(cls.count(i),0,0,(d%2)-1,d) for i,d in enumerate(degrees)]
        g=[(c,tuple(sorted(cls[j]for j in a))) for c,a in zip(cls,adj)]
        counts=Counter(g)
        for p in range(1<<n):
            if not all(sum(p>>j&1 for j in a)==len(a)//2 for a in adj):continue
            total+=1
            z=Counter(g[i] for i in range(n) if p>>i&1)
            assert symmetric(K,list(counts),list(counts.values()),[z[r] for r in counts])
    return total

if __name__=='__main__':
    n=small()
    print(n)
    assert n==1582
