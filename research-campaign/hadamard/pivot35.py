"""OpenAI Codex. Two-sided rank-one pruning for exceptional neighborhoods."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def inverse(A,scale):
    # Return scale * determinant and scale * adjugate of A / scale.
    n=len(A)
    B=[row+[int(i==j)for j in range(n)] for i,row in enumerate(A)]
    last=1
    for i,row in enumerate(B):
        diag=row[i]
        assert diag
        for j,b in enumerate(B):
            if i==j:continue
            B[j]=[(diag*x-b[i]*y)//last for x,y in zip(b,row)]
        last=diag
    power=scale**(n-1)
    assert last%power==0
    Q=[[x*scale//power for x in row[n:]] for row in B]
    assert all(sum(x*y for x,y in zip(row,col))*power == (i==j)*last*scale
               for i,row in enumerate(A) for j,col in enumerate(Q))
    return last//power,Q


def start(r,fixed,n):
    A=[[(23*(24*(i==j)-1)-x*y)//4 for j,y in enumerate(r)] for i,x in enumerate(r)]
    d=[0]*n+[3]*(len(r)-n)
    for i,j in fixed:
        A[i][j]+=23
        A[j][i]+=23
        if i>=n:d[i]-=1
        if j>=n:d[j]-=1
    m=sum(d)//2
    assert sum(d)==2*m and m+len(fixed)==35
    l=max(m,1)
    T=[[l*(x-23*d[i]*(i==j))+23*d[i]*d[j] for j,x in enumerate(row)]for i,row in enumerate(A)]
    W=[[x+23*d[i]*(i==j) for j,x in enumerate(row)]for i,row in enumerate(A)]
    return d,inverse(T,l),inverse(W,1)


def restrict(Q,keep):
    return [[Q[i][j] for j in keep]for i in keep]


def update(X,D,v,k,keep):
    old,Q=X
    new=[[(D*Q[i][j]+k*v[i]*v[j])//old for j in keep]for i in keep]
    return D,new


def prepare(d,T,W):
    m=sum(d)//2
    D,Q=T
    P,H=W
    y=[sum(x*r for x,r in zip(row,d))//m for row in Q]
    assert all(t*m==sum(x*r for x,r in zip(row,d)) for t,row in zip(y,Q))
    s=sum(x*r for x,r in zip(y,d))
    def test(i,j):
        a=Q[i][i]+Q[j][j]+2*Q[i][j]-2*(y[i]+y[j])
        E=((m-1)*D+23*(m*a+s))//m if m>1 else D
        F=P-23*(H[i][i]+H[j][j]-2*H[i][j])
        return E,F
    def step(i,j,keep):
        E,F=test(i,j)
        v=[a+b-c for a,b,c in zip(Q[i],Q[j],y)]
        w=[a-b for a,b in zip(H[i],H[j])]
        return update(T,E,v,-23,keep),update(W,F,w,23,keep)
    return test,step


def explore(d,cells,T,W,stats):
    stats['nodes']+=1
    if T[0]>0 or W[0]<0:return
    assert T[0]<0<W[0]
    if sum(d)<=2:return
    test,step=prepare(d,T,W)
    # First branch on vertices of low residual degree.
    n=len(d)
    viable=[[]for _ in d]
    for i,j in combinations(range(n),2):
        E,F=test(i,j)
        if E<=0<=F:
            viable[i].append((j,E,F))
            viable[j].append((i,E,F))
    def key(i):
        return len(viable[i])>=d[i],d[i],sum(-F*T[0]-E*W[0] for j,E,F in viable[i]),i
    a=min(range(n),key=key)
    if len(viable[a])<d[a]:return
    options=[j for j,E,F in viable[a]]
    for chosen in combinations(options,d[a]):
        if any(j not in chosen and k in chosen and cells[j]==cells[k]for j,k in combinations(options,2)):continue
        left=list(d)
        l,u=T,W
        advance=step
        for count,b in enumerate(chosen):
            final=count+1==len(chosen)
            left[a]-=1
            left[b]-=1
            keep=[i for i,k in enumerate(left)if k] if final else range(n)
            l,u=advance(a,b,keep)
            if l[0]>0 or u[0]<0:break
            assert l[0]<0<u[0]
            if not final:_,advance=prepare(left,l,u)
        else:
            groups=[(cells[i],i in chosen) for i in keep]
            explore([left[i]for i in keep],groups,l,u,stats)


def checked_updates():
    cases=json.loads(Path(__file__).with_name('bulk35.json').read_text())
    count=0
    for _,n,r,fixed,_ in cases:
        d,T,W=start(r,fixed,n)
        keep=range(23)
        i,j=[j for j,k in enumerate(d) if k][:2]
        test,step=prepare(d,T,W)
        expected=start(r,fixed+[[i,j]],n)
        assert test(i,j)==tuple(x[0] for x in expected[1:])
        assert step(i,j,keep)==expected[1:]
        count+=1
    assert count==86
    print('verified first updates',count)


def replay(first=0,end=39):
    cases=json.loads(Path(__file__).with_name('bulk35.json').read_text())
    total=Counter()
    for idx,(p,n,r,fixed,size) in enumerate(cases):
        if not first<=idx<end:continue
        d,T,W=start(r,fixed,n)
        keep=[i for i,k in enumerate(d)if k]
        cells=[tuple(a for a,b in fixed if b==i)for i in keep]
        stats=Counter()
        explore([d[i] for i in keep],cells,(T[0],restrict(T[1],keep)),(W[0],restrict(W[1],keep)),stats)
        print(idx,size,stats,flush=True)
        total.update(stats)
    print('total',total,flush=True)


if __name__=='__main__':
    import sys
    checked_updates()
    replay(*map(int,sys.argv[1:]))
