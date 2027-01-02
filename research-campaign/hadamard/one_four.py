"""Enumerate neighbors of a unique degree-four vertex."""
from degree_four import profiles,states
from edge_energy import vectors,product,loss,multisets
from collections import Counter
from fractions import Fraction as Q
from math import lcm

def survivors():
    for p in profiles(1):
        for m,h,row in states(p):
            for v in product(*(vectors(t,c,s,(i+m)%2) for i,(t,(c,s)) in enumerate(zip(p,row)))):
                rows=[(i,x) for i,l in enumerate(v) for x in l]
                s,b,q,t=loss(m,rows)
                if 5*s>=b:yield p,m,h,rows,s,q,t

def picks(counts,left):
    if not counts:
        if not left:yield []
        return
    for k in range(min(left,counts[0])+1):
        for l in picks(counts[1:],left-k):yield [k]+l

def star(m,rows,s,q,t):
    center_degree=rows[-1][0]
    assert center_degree in (4,5) and m>center_degree
    ct=Counter(x for x in rows if x[0] in (1,2,3))
    d=[i for i,j in rows]
    f=[Q(1,24-4*i) for i in d]
    x,y,z=[sum(w*i**j for w,i in zip(f,d)) for j in range(3)]
    z+=Q(m,4)
    def inv(c):
        F=sum(w*v for w,v in zip(f,c))
        K=sum(w*v*i for w,v,i in zip(f,c,d))
        U=(F*z-y*K)/((1-x)*z+y*y)
        V=(K+y*U)/z
        return [w*(v+U-i*V) for w,i,v in zip(f,d,c)]
    def column(i):
        w=inv([(j==i)+(j==22)-Q(k,m) for j,k in enumerate(d)])
        h=w[-1]-sum(b*k for b,k in zip(w,d))/m
        return w,[w[l]+h+Q((i==l)*m-1,4*m) for l in range(22)]
    mat={}
    for pick in picks(list(ct.values()),center_degree):
        ix=[rows.index(z)+j for z,a in zip(ct,pick) for j in range(a)]
        A=[]
        for i in ix:
            if i not in mat:mat[i]=column(i)
            A.append([mat[i][1][l] for l in ix]+[q[i]+q[-1]-t])
        A.append([q[l]+q[-1]-t for l in ix]+[s])
        for i in range(center_degree):
            assert A[i][i]>0
            for j in range(i+1,center_degree+1):
                h=A[j][i]/A[i][i]
                for k in range(i+1,center_degree+1):A[j][k]-=h*A[i][k]
        if A[-1][-1]<0:continue
        beta=[0]*center_degree
        for i in reversed(range(center_degree)):
            beta[i]=(A[i][-1]-sum(A[i][k]*beta[k] for k in range(i+1,center_degree)))/A[i][i]
        qq=[v-sum(mat[j][0][i]*b for j,b in zip(ix,beta)) for i,v in enumerate(q)]
        dd=[j-(i in ix) if i!=22 else 0 for i,j in enumerate(d)]
        yield ix,qq,dd,A[-1][-1]

def refine(qq,dd,s):
    k=sum(dd)//2
    w=lcm(*(v.denominator for v in qq))*k
    q=[int(i*w) for i in qq]
    t=sum(i*j for i,j in zip(q,dd))//k
    stubs=sorted(i for i,j in zip(q,dd) for _ in range(j))
    V=4*sum((stubs[i]+stubs[-i-1]-t)**2 for i in range(k))
    W=2*sum(sum(sorted((v+b-t)**2 for j,b in enumerate(q) if i!=j and dd[j])[:dd[i]]) for i,v in enumerate(q))
    return max(V,W)<=3*s*w*w
def candidates():
    for p,m,h,r,s,q,t in survivors():
        for ix,qq,dd,b in star(m,r,s,q,t):
            if refine(qq,dd,b):
                assert m==h
                yield p,m,r,ix,dd
def range_dot(v,x):
    k=11+2*x
    return (2*sum(v[:k])-sum(v),2*sum(v[len(v)-k:])-sum(v))
def dual(m,r):
    d,u=zip(*r)
    U=sum(u)
    for v in multisets(23,U,(U+m)//2):
        if all(range_dot(v,z)[0]<=i+z<=range_dot(v,z)[1] for i,z in r):
            yield v
