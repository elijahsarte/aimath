"""Recover dual degrees of hypothetical normalized sign columns from one Gram."""
from pathlib import Path
from ast import literal_eval
from collections import Counter
from itertools import combinations

N=23
records=Path(__file__).resolve().parents[2]/'HadamardMaximalDeterminant/Hadamard/Certificates/Order23Data.lean'

def gram(X):
    return [[sum(a*b for a,b in zip(x,y)) for x in X] for y in X]

def normalize(rows):
    return [[(1 if sum(row)%4==3 else -1)*x for x in row] for row in rows]

def witness():
    src=records.read_text().split('def witness23 : ZMatrix 23 := ')[1]
    X=literal_eval(src.split('\n]')[0].replace('!','')+']')
    X=normalize(X)
    X=list(zip(*normalize(list(zip(*X)))))
    assert all(sum(row)%4==3 and len(row)==N for row in X)
    return X

def weights(G):
    assert all(t%4==3 for row in G for t in row)
    return [[(t+1)//4 if i!=j else 0 for j,t in enumerate(row)] for i,row in enumerate(G)]

def dual_value(x,A):
    c=sum(x)
    return (1-c*c)//8+sum(A[i][j]*x[i]*x[j] for i,j in combinations(range(N),2))

def third(G,x,d,h):
    norm=sum(sum(t*v for t,v in zip(row,x))**2 for row in G)
    num=24**3-3*24**2+72*(23+8*d)-529+184*d+8*h-16*d*d-norm
    assert num%32==0
    F=num//32
    feasible=[T for T in range(d*(d-1)//2+1)
              if 0<=F-d+2*T<=d*(22-d) and 0<=h-F-3*T<=(22-d)*(21-d)//2]
    return F,feasible

def bound(O,p,h):
    B=h-O
    assert B>=0
    return O-2*p+min(B,2*p)+2*(max(0,B-2*p)//6)

def check(X):
    Y=list(zip(*X))
    G=gram(X)
    H=gram(Y)
    A,B=weights(G),weights(H)
    a,b=list(map(sum,A)),list(map(sum,B))
    u=[(sum(x)+1)//4 for x in X]
    v=[(sum(x)+1)//4 for x in Y]
    m=sum(a)//2
    assert sum(2*z*z-z for z in v)==m
    assert sum(u)==sum(v)
    for d,z in zip(a,u):
        assert (z-d-m)%2==0
    for j,y in enumerate(Y):
        O=sum(z%2 for z in u)
        p=sum(z%2 for z,t in zip(u,y) if t==-1)
        h=sum(b)//2
        assert -bound(O,O-p,h)<=b[j]+v[j]<=bound(O,p,h)
        delta=sum(2*t*(t-1) for i,row in enumerate(B) for t in row[:i])
        diff=dual_value(y,A)-b[j]
        assert 0<=diff<=delta and diff%4==0
        assert sum(z*t for z,t in zip(y,u))==b[j]+v[j]
        assert sum(t*t for t in H[j])==551+8*dual_value(y,A)
        if all(t in (0,1) for row in B for t in row):
            F,feasible=third(G,y,b[j],sum(b)//2)
            T=sum(B[i][k]*B[i][j]*B[j][k] for i,k in combinations(range(N),2))
            assert T in feasible and F==sum(B[j][k]*b[k] for k in range(N))-4*T
    print('products',Counter(G[i][j] for i,j in combinations(range(N),2)))
    print('weighted size',m,'degrees',Counter(a),'row budget',Counter(u))

if __name__=='__main__':
    X=witness()
    check(X)
    check(list(zip(*X)))
