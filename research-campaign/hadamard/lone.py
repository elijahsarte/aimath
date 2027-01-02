"""Square obstruction on terminal lone-seven blocks."""
from itertools import product
from math import isqrt
from terminals import enumerate_attachments
from reverse import terminal_matrix,adjugate


def data(t):
    assert t==7
    return [[23,7],[7,23]],[x for x in product((-5,-1,3),repeat=2)
                          if -5 not in x or -1 in x],None


def inspect(blocks,V):
    G=terminal_matrix(7,blocks,data)
    v,A=adjugate(G)
    assert v==V
    sizes=[1,1]+[s for s,x in blocks]
    return inspect_column(G,V,A,sizes)


def inspect_column(G,V,A,sizes):
    starts=[sum(sizes[:i]) for i in range(len(sizes))]
    groups=range(len(sizes))
    c=sum(s*(A[i][i]-A[i][i+s-1]) for s,i in zip(sizes,starts))
    T=[[A[i][j] for j in starts] for i in starts]
    for a,i in enumerate(starts):
        T[a][a]=A[i][i+sizes[a]-1]
    out=[]
    row=[1]
    def walk(i,value):
        if i==len(sizes):
            if value==V:
                out.append(tuple(row))
            return
        z=2*sum(a*b for a,b in zip(row,T[i]))
        for x in range(-sizes[i],sizes[i]+1,2):
            row.append(x)
            walk(i+1,value+x*(z+x*T[i][i]))
            row.pop()
    walk(1,c+T[0][0])
    ij=[(i,j) for i in groups for j in range(i+1)]
    target=[sum(G[r][s] for r in range(starts[i],starts[i]+sizes[i])
                for s in range(starts[j],starts[j]+sizes[j])) for i,j in ij]
    vecs=[[v[i]*v[j] for i,j in ij] for v in out]
    assert not span(vecs,target,3)
    return len(out)


def span(vecs,target,p):
    basis={}
    for z in vecs+[target]:
        row=[x%p for x in z]
        for j,v in basis.items():
            if row[j]:
                row=[(a-row[j]*b)%p for a,b in zip(row,v)]
        if z is target:
            return not any(row)
        if any(row):
            k=next(i for i,x in enumerate(row) if x)
            u=pow(row[k],-1,p)
            basis[k]=[(a*u)%p for a in row]


if __name__=='__main__':
    out=enumerate_attachments(7,data)
    assert len(out)==11228
    squared=0
    for key,V in out.items():
        if isqrt(V)**2==V:
            squared+=1
            valid=inspect(key,V)
            print(isqrt(V)//2**22,valid,flush=True)
    assert squared==22
