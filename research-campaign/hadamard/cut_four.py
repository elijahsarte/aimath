"""OpenAI Codex — projected single-column signs in the degree-four case."""
from joint_four import passed,Counter,lru_cache
from shape_four import solve
from itertools import product


@lru_cache(None)
def types(K):
    result={}
    for z in product(*(range(-t,t+1,2) for t,d,u in K)):
        if (sum(z)+1)%4:continue
        v=(sum(z)+1)//4
        b=sum(x*u for x,(_,_,u) in zip(z,K))-v
        if b<0:continue
        D=sum(x*d for x,(_,d,_) in zip(z,K))
        result.setdefault((b,v),[]).append((z,D))
    return result


def psd(A):
    while A:
        pivot=A[0][0]
        if pivot<0:return False
        if not pivot:
            if any(A[0]):return False
            A=[r[1:] for r in A[1:]]
        else:
            A=[[x*pivot-y*row[0] for x,y in zip(row[1:],A[0][1:])] for row in A[1:]]
    return True


def images(r,K,L,w):
    n=len(K)
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K)] for i,(t,*_) in enumerate(K)]
    T=types(tuple((t,d,u)for t,_,__,u,d in K))
    cols=[]
    U=sum(u for _,u in r)
    for b,v in set(w):
        if (b,v) not in T:return
        o=sorted(y for x,y in w if x)
        if b:o.remove(v)
        lo,hi=sum(o[:b]),sum(o[len(o)-b:])
        col=[]
        for z,D in T[b,v]:
            k=D-23*v+U+b
            if k%4 or not 4*lo<=k<=4*hi:continue
            col.append(z)
        if not col:return
        cols.append((len(col),b,v,col))
    cols.sort()
    W=[0]*n
    def mul(x,y):return sum(i*j for i,j in zip(x,y))
    basis=[[int(i==j) for i in range(n)] for j in range(n)]
    inv=[]
    for y in basis:
        f,N=solve(G,y)
        inv.append(f)
    rhs=[[t*(4*u-1),t*(d+u),t*(23*u-U-d)+4*sum(a*row[3] for a,row in zip(L[i],K))] for i,(t,_,__,u,d) in enumerate(K)]
    E=[[1,v,b] for b,v in w]
    coeff=[[mul(x,y) for x in inv] for y in zip(*rhs)]
    R=[[mul(x,y)*N-mul(z,h) for y,h in zip(zip(*E),zip(*rhs))] for x,z in zip(zip(*E),coeff)]
    assert all(R[i][i]>=0 for i in range(3))
    records={}
    for _,b,v,col in cols:
        keep=[]
        for z in col:
            surplus=N-mul(z,[mul(y,z) for y in inv])
            if surplus<0:continue
            diff=[N*y-mul(z,q) for q,y in zip(coeff,[1,v,b])]
            if any(d*d>surplus*R[i][i] for i,d in enumerate(diff)):continue
            if psd([row+[a] for row,a in zip(R,diff)]+[diff+[surplus]]):keep.append(z)
        if not keep:return
        records[b,v]=keep
    return records


def moments(r,K,L,w,opt):
    U=sum(u for _,u in r)
    target=[]
    for i,(t,_,__,u,d) in enumerate(K):
        target.extend([t*(4*u-1),t*(d+u),t*(23*u-U-d)+4*sum(a*row[3] for a,row in zip(L[i],K))])
        target.extend(4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K[:i+1]))
    families=[]
    for (b,v),size in sorted(Counter(w).items()):
        options=[]
        for z in opt[b,v]:
            a=[]
            for i,x in enumerate(z):
                a.extend([x,x*v,x*b])
                a.extend(x*y for y in z[:i+1])
            options.append(a)
        families.append((size,options))
    return target,families
