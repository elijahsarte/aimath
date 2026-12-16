"""OpenAI Codex. Exact integer type-sum feasibility by dictionary cuts."""
from cut_four import passed, images, moments, Counter
from cone_four import feasible


def integer(target,families,limit=120):
    # Add demand per dual-column class.
    h=len(families)
    columns=[]
    for i,(size,options) in enumerate(families):
        target=target+[size]
        columns.extend(o+[int(i==j) for j in range(h)] for o in options)
    n=len(columns)
    # Independent equality rows via fraction-free pivoting, then feasibility with Gomory cuts.
    A=[list(x)+[y] for x,y in zip(zip(*columns),target)]
    from math import gcd
    def norm(row):
        g=gcd(*row)
        return [x//g for x in row] if g>1 else row
    def pivot(i,j):
        r=A[i]
        if r[j]<0:r=A[i]=[-x for x in r]
        for a,row in enumerate(A):
            if i==a or not row[j]:continue
            b=row[j];p=r[j]
            A[a]=norm([x*p-y*b for x,y in zip(row,r)])
    basic=[]
    rank=0
    for j in range(n):
        i=next((i for i in range(rank,len(A)) if A[i][j]),None)
        if i is None:continue
        A[rank],A[i]=A[i],A[rank]
        pivot(rank,j)
        basic.append(j)
        rank+=1
    if any(row[-1] for row in A[rank:]):return 'linear'
    del A[rank:]
    for _ in range(limit):
        # Zero-cost dual simplex using Bland ties.
        for step in range(300):
            i=min((i for i,r in enumerate(A) if r[-1]<0),key=basic.__getitem__,default=None)
            if i==None:break
            j=next((j for j,x in enumerate(A[i][:-1]) if x<0),None)
            if j==None:return 'negative'
            pivot(i,j)
            basic[i]=j
        else:return 'slow'
        cuts=[]
        for j,r in zip(basic,A):
            assert r[j]>0 and r[-1]>=0
            if r[-1]%r[j]:
                # A nonnegative integral weighted sum is at least its positive residue.
                cut=[-(x%r[j]) for x in r]
                cuts.append(cut)
        if not cuts:return 'yes'
        cut=min(cuts,key=lambda v:sum(bool(x) for x in v))
        for row in A:row.insert(-1,0)
        basic.append(n)
        n+=1
        A.append(cut[:-1]+[1,cut[-1]])
    return 'limit'

if __name__=='__main__':
    C=Counter()
    for m,r,K,L,w in passed():
        if m not in [29,33]:continue
        options=images(r,K,L,w)
        if not options:continue
        result=integer(*moments(r,K,L,w,options),limit=20)
        C[m,result]+=1
        print(m,result,flush=True)
    print(C)
