"""Exact positive definite relaxed witnesses for each surviving attachment."""
from itertools import product
from math import lcm
from extensions import claim, cores
from seven import blocks, RECORD, ceiling


def volume(A,p,rows,h):
    n=len(A)
    den=lcm(*(20+4*i for i in p))
    vals=[i*den//(20+4*i) for i in p]
    rest=den-sum(vals)
    assert rest>0 and len(rows)==len(vals)
    t=[sum(v*x[j] for v,x in zip(vals,rows)) for j in range(n)]
    M=[[den*rest*A[i][j]-t[i]*t[j]-rest*sum(v*x[i]*x[j] for x,v in zip(rows,vals))
         for j in range(n)] for i in range(n)]
    pivot=1
    for i in range(n):
        if M[i][i]<=0:
            return 0
        for j in range(i+1,n):
            for k in range(i+1,n):
                a=M[i][i]*M[j][k]-M[j][i]*M[i][k]
                assert a%pivot==0
                M[j][k]=a//pivot
        pivot=M[i][i]
    assert h*pivot%(den*rest)**n==0
    return h*pivot//(den*rest)**n


def find(t,A):
    n=len(A)
    for h,w,p in blocks(23-n):
        if max(p)>5 or len(p)>7:
            continue
        for x in product((-1,3),repeat=n):
            if x[-1]!=-1 and x[0]==-1:
                continue
            rows=[x]+[(-1,)*n]*(len(p)-1)
            v=volume(A,p,rows,h)
            if v>=RECORD**2:
                return p,x,ceiling(v)
    return None


if __name__=='__main__':
    count = 0
    for t,A in cores():
        if claim(t,tuple(A[-1][:-1])):
            witness = find(t,A)
            assert witness is not None
            count += 1
            print(t,A[-1][:-1],witness)
    assert count==11
