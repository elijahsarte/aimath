"""OpenAI Codex — degree-three tip collision partitions for m=28."""
from itertools import product,combinations_with_replacement as comb
from collections import Counter
from residual_four import patterns

def profiles():
    for h in [0,1]:
        for linked in comb(range(1,4),4-h):
            for plain in comb(range(4),11+h):
                if sum(linked)+sum(plain)!=9:continue
                e=(sum(i*i for i in linked+plain)-17-4*h)//2
                if not 0<=e<=(4-h)*(3-h)//2:continue
                yield h,linked,plain,e

def coarse(h,linked,plain,e):
    types=sorted((n,3-s,c,s) for c,V in enumerate((plain,linked)) for s,n in Counter(V).items() if s<3)
    for edges in patterns(types):
        a=sum(k for i,j,k in edges if types[i][2] and types[j][2])
        if a>6:continue
        yield types,edges,a

from shape_four import solve

def lift(h,linked,plain,T,E):
    classes=T+[(V.count(3),0,c,3) for c,V in enumerate((plain,linked)) if 3 in V]
    sizes=[t for t,*_ in classes]
    n=len(sizes)
    leaves={}
    for i,(t,d,c,s) in enumerate(classes):
        if s>c:
            leaves[i]=len(sizes)
            sizes.append(t*(s-c))
    sizes.extend([2-h,h,1])
    N=len(sizes)
    L=[[0]*N for _ in sizes]
    for i,j,e in E:
        L[i][j]+=e;L[j][i]+=e
    for i,(t,d,c,s) in enumerate(classes):
        L[i][-1]=L[-1][i]=t*c
        if i in leaves:L[i][leaves[i]]=L[leaves[i]][i]=t*(s-c)
    # A unique edge among center and leaves.
    if h:
        assert sizes[-3]==1
        for row in L: del row[-3]
        del sizes[-3],L[-3]
        L[-2][-1]=L[-1][-2]=1
    else:
        assert sizes[-2]==0
        for row in L:del row[-2]
        del sizes[-2],L[-2]
        L[-2][-2]=2
    assert sum(sizes)==23 and sum(map(sum,L))==56
    assert all(sum(row)==s*(3 if i<n else 1 if i<len(sizes)-1 else 4) for i,(row,s) in enumerate(zip(L,sizes)))
    return classes,sizes,L

def project(classes,sizes,L):
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,a in enumerate(sizes)] for i,t in enumerate(sizes)]
    rhs=[3*t for t in sizes[:-1]]+[7]
    x,N=solve(G,rhs)
    delta=23*N-sum(i*j for i,j in zip(x,rhs))
    if delta<0:return False
    lo=hi=0
    for i,(t,d,c,s) in enumerate(classes):
        if d<1:continue
        stubs=sorted(v for j,v in enumerate(x[:len(classes)]) for _ in range(L[i][j]))
        assert len(stubs)==d*t
        total=sum(stubs)
        maximum=sum(sum(stubs[j:j+d])**2 for j in range(0,len(stubs),d))
        if d==1:
            minimum=maximum
        elif d==2:
            minimum=sum((stubs[j]+stubs[-j-1])**2 for j in range(t))
        else:
            minimum=(total**2+t-1)//t
        lo+=16*(minimum*t-total**2)*360360//t
        hi+=16*(maximum*t-total**2)*360360//t
    return lo<=360360*36*delta*N and hi>=360360*12*delta*N

def projected():
    for prof in profiles():
        h,linked,plain,e=prof
        for T,E,a in coarse(*prof):
            liftdata=lift(h,linked,plain,T,E)
            if project(*liftdata):yield h,e,a,liftdata


def signature(data):
    classes,sizes,L=data
    n=len(sizes)
    F=[1]*n
    center=[0]*(n-1)+[1]
    x=[1]*len(classes)+[-1]*(n-len(classes))
    r=[3]*(n-1)+[7]
    def step(a):
        dot=sum(x*t for x,t in zip(a,sizes))
        out=[]
        for i,row in enumerate(L):
            num=4*sum(x*y for x,y in zip(a,row))
            assert num%sizes[i]==0
            out.append(24*a[i]-dot+num//sizes[i])
        return out
    def dot(a,b):
        return sum(i*j*k for i,j,k in zip(sizes,a,b))
    def gram(a,b):
        return 24*dot(a,b)-dot(F,a)*dot(F,b)+4*sum(x*sum(y*z for y,z in zip(row,b)) for row,x in zip(L,a))
    F1,C1,X1,R1=map(step,(F,center,x,r))
    F2=step(F1)
    return ((gram(C1,C1),gram(C1,F1),gram(F1,F1),gram(C1,F2),dot(F2,F2)),
            (dot(X1,X1),dot(X1,R1),dot(R1,R1),gram(X1,R1),gram(R1,R1)))

def cross():
    rows=list(projected())
    for h,e,a,data in rows:
        A,B=signature(data)
        for g,f,b,d in rows:
            if (g,f,b)==(h,a,e) and signature(d)==(B,A):
                yield data,d
