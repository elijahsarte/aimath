"""Reverse cloning for two seven entries in a normalized order 23 Gram."""
from terminals import enumerate_core
from two_rows import data
from seven import RECORD, ceiling
from math import isqrt

N=23
LIMIT=RECORD**2


def terminal(t,blocks):
    return terminal_matrix(t,blocks,data)


def terminal_matrix(t,blocks,data):
    A,X,_=data(t)
    n=len(A)
    partition=[(b,col) for b,(size,col) in enumerate(blocks) for _ in range(size)]
    G=[row+[x[i] for b,x in partition] for i,row in enumerate(A)]
    G+=[list(x)+[3 if b==c else -1 for c,y in partition] for b,x in partition]
    assert len(G)==N
    for i in range(N):
        G[i][i]=23
    return G


def adjugate(G):
    M=[row+[int(i==j) for j in range(N)] for i,row in enumerate(G)]
    old=1
    for i,u in enumerate(M):
        p=u[i]
        assert p>0
        for j,v in enumerate(M):
            if j==i:
                continue
            a=v[i]
            for k in range(i+1,2*N):
                v[k]=(p*v[k]-a*u[k])//old
        old=p
    return old,[row[N:] for row in M]


def groups(G,n):
    classes={}
    for i in range(n,N):
        key=tuple(G[i][:i]+[3]+G[i][i+1:])
        classes.setdefault(key,[]).append(i)
    return list(classes.values())


def predecessors(G,V,t,A):
    return binary_predecessors(G,V,data(t)[1],A,True)


def binary_predecessors(G,V,allowed,A,double_seven=False):
    n=len(allowed[0])
    exterior=groups(G,n)
    L = min(69,max(sum(abs(z+1) for z in row) for row in G))
    for group in exterior:
        if len(group)<2:
            continue
        v,u=group[:2]
        gamma=A[v][v]
        assert V>20*gamma
        room=(V-LIMIT)*V
        # Bound the number of changed entries by two Cauchy inequalities.
        max_changes=0
        for k in range(1,N-1):
            norm=L*k
            if double_seven:
                norm=min(norm,k*(20+3*k)+min(8*k*(k-1)//2,16))
            if 4*(V-20*gamma)*V*k*k<=5*room*norm:
                max_changes=k
        if not max_changes:
            continue
        parts=[[i for i in p if i!=u and i!=v] for p in exterior]
        parts=sorted([p for p in parts if p],key=len,reverse=True)
        delta=[0]*N
        def visit(start,left,e,f):
            if 0<f and 4*(V-20*gamma)*f+80*e*e<=5*room:
                loss=16*gamma*f-8*e*V-16*e*e
                if loss<=room and (40*gamma-V)*f>=10*e*(V+4*e):
                    assert loss>0 and loss%V==0
                    new=[row[:] for row in G]
                    for i,z in enumerate(delta):
                        new[i][v]=new[v][i]=G[i][v]+4*z
                    yield new,V-loss//V
            if not left:
                return
            for j in range(start,len(parts)):
                p=parts[j]
                i=p[0]
                sign=(1-G[i][v])//2
                b=A[i][i]
                c=A[i][p[-1]]
                inc=sign*sum(a*z for a,z in zip(A[i],delta) if z)
                top=min(len(p),left)
                for count in range(1,top+1):
                    delta[p[count-1]]=sign
                    yield from visit(j+1,left-count,e+count*sign*A[v][i],
                                     f+count*(b+(count-1)*c+2*inc))
                for i in p[:top]:
                    delta[i]=0
        for x in allowed:
            delta[:n]=[(a-b)//4 for a,b in zip(x,G[v][:n])]
            changed=sum(z!=0 for z in delta)
            if changed>max_changes:
                continue
            e=sum(a*z for a,z in zip(A[v],delta) if z)
            f=sum(delta[i]*delta[j]*A[i][j] for i in range(n) for j in range(n))
            yield from visit(0,max_changes-changed,e,f)


def maximum_clone(G,A,V,n):
    best=V*V
    for i in range(n,N):
        for j in range(i+1,N):
            if G[i][j]==3:
                b=40*V*max(A[i][i],A[j][j])-400*(A[i][i]*A[j][j]-A[i][j]**2)
                best=max(best,b)
    assert best%V==0
    return best//V


def verify(t):
    n=len(data(t)[0])
    out=enumerate_core(t)
    assert len(out)=={-1:184,3:70,0:125}[t]
    counts={}
    seen=set()
    def visit(G,V,old,level):
        key=tuple(tuple(row) for row in G)
        if key in seen:
            return
        total,A=adjugate(G)
        assert total==V and V>=LIMIT
        if maximum_clone(G,A,V,n)!=old:
            return
        seen.add(key)
        counts[level]=counts.get(level,0)+1
        assert isqrt(V)**2!=V,(t,G,V)
        for H,value in predecessors(G,V,t,A):
            assert LIMIT<=value<V
            visit(H,value,V,level+1)
    for key,V in out.items():
        visit(terminal(t,key),V,V,0)
    return counts


if __name__=='__main__':
    assert 69*(529-69)**22<22**22*LIMIT
    for t in (-1,3,0):
        print(t,verify(t),flush=True)
