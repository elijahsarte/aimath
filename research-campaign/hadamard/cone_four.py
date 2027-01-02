"""OpenAI Codex — exact integer pivots for a relaxed type-sign cone."""
from cut_four import passed, images, moments, Counter

def feasible(target,families):
    h=len(families)
    columns=[]
    for i,(size,options) in enumerate(families):
        target=target+[size]
        columns.extend(o+[int(i==j) for j in range(h)] for o in options)
    n=len(columns)
    signs=[1 if x>=0 else -1 for x in target]
    # Nonnegative RHS and all artificial variables basic
    rows=[[x if t>=0 else -x for x in r]+[abs(t)] for r,t in zip(zip(*columns),target)]
    index=list(range(n,n+len(rows)))
    for i,r in enumerate(rows):
        r[-1:-1]=[int(i==j) for j in range(len(rows))]
    cost=[sum(v)-int(j>=n) for j,v in enumerate(zip(*rows))]
    cost[-1]+=1
    prev=1
    for step in range(300):
        if cost[-1]==0:return True
        assert cost[-1]>0
        col=max(range(len(cost)-1),key=cost.__getitem__)
        if cost[col]<=0:
            # Verify a separating vector independently of pivot arithmetic.
            price=[s*(x+prev) for s,x in zip(signs,cost[n:-1])]
            dot=lambda a,b:sum(x*y for x,y in zip(a,b))
            assert dot(price,target)>0 and all(dot(price,c)<=0 for c in columns)
            return False
        pivot=None
        for j,r in enumerate(rows):
            if r[col]<=0:continue
            if pivot is None or (r[-1]*rows[pivot][col],index[j])<(rows[pivot][-1]*r[col],index[pivot]):
                pivot=j
        assert pivot is not None
        a=rows[pivot]
        scale=a[col]
        def eliminate(row):
            b=row[col]
            if not b and scale==prev:return row
            return [(scale*x-b*y)//prev for x,y in zip(row,a)]
        cost=eliminate(cost)
        rows=[eliminate(r) if i!=pivot else r for i,r in enumerate(rows)]
        index[pivot]=col
        prev=scale
    return None


if __name__=='__main__':
    C=Counter()
    for m,r,K,L,w in passed():
        if m not in [29,33]:continue
        options=images(r,K,L,w)
        if not options:continue
        v=feasible(*moments(r,K,L,w,options))
        C[m,v]+=1
        if sum(C.values())%50==0:print(C,flush=True)
    print(C)
    assert C == {(29,True):10,(29,False):1,(33,True):29,(33,False):13}
