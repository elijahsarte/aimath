"""OpenAI Codex. Fixed-p relaxed endpoint tests and exact finite kernel order."""
from fractions import Fraction as F
from math import comb
from centroid_product import polynomial, divide, mul
from centroid_sharp import parameters


def check(bs,ds,p):
    X,a,_=parameters(bs,ds)
    Q=divide(ds,polynomial(bs)+[F(0)]*(p+18))
    V=polynomial(ds)
    # Endpoint multipliers after extracting a fixed coefficient.
    def divide_Q(row):
        return divide(bs,mul(row,V)[:p])
    G=divide_Q([comb(2*p-1,i) for i in range(p)])
    g=[v/comb(2*p,s) for s,v in enumerate(G)]
    assert g[0]==1 and all(z+x>=2*y for x,y,z in zip(g,g[1:],g[2:]))
    assert max(g)==max(g[0],g[-1])
    passes=X*max(g)<=1+2*a
    B=[]
    U=[]
    for m in range(15):
        tail=[(-1)**i*Q[m+1+i] for i in range(p)]
        K=divide_Q(mul(tail,[comb(2*p,i) for i in range(p)])[:p])
        B.append([v/comb(2*p,s) for s,v in enumerate(K)])
        U.append(1-sum(Q[:m+1])/X)
    rows=0
    for s in range(p):
        q=F(2*p-s,2*p)
        L=X*g[s]/(F(1,2)+a)
        for i in range(15):
            assert B[i][s]>=0
            for j in range(i):
                assert B[i][s]*U[j]>=B[j][s]*U[i]
        for n in range(p+1,p+16):
            weights=[F(comb(n+p-2-i,2*p-1),comb(n+p-1,2*p)) for i in range(n-p)]
            E=sum(w*b[s] for w,b in zip(weights,B))
            loss=sum(w*u for w,u in zip(weights,U))
            assert E*a<=loss*(X*g[s]-q)
            T=(1-loss)*L+E
            if a:
                assert T<=L+loss/a*(L/2-q)
            if passes:
                assert T<=2+F(s,n+p-s)
            rows+=1
    return passes,rows


if __name__=='__main__':
    assert __debug__
    samples=[([],[]),([F(3,5)],[]),([],[F(1,2)]*2),([],[F(3,5)]*2),
             ([F(1,3),F(1,8)],[F(2,5)]),([F(1,20)]*4,[F(1,9)]*3)]
    results=[[check(bs,ds,p) for p in range(1,17)] for bs,ds in samples]
    print('fixed transfers',sum(n for row in results for _,n in row))
    print('endpoint passes',[[p for p,(v,_) in enumerate(row,1) if v] for row in results])
