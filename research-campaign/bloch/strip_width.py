"""Quadratic width corrections across lifted strips."""
from strip_weights import check,labels,paths,Q,product,matrix,AG,S,mass
from three_shear15 import I,EDGES,det,ROT,mm,tr

def verify(s,ratio,costs=None,anis=(0,0,0),off=0):
    M=matrix(s)
    delta=[-v*v*ratio for v in s]
    A=[[I[i][j]+M[i][j]+sum(x*(-d,c)[i]*(-d,c)[j] for x,(c,d) in zip(delta,ROT)) for j in range(2)] for i in range(2)]
    D=det(A)
    assert D.sign()>0
    P=S(1)
    for v in EDGES:
        P=P*sum(sum(A[i][j]*v[j] for j in range(2))**2 for i in range(2))
    C=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    E=mm(C,tr(C))
    B=[[E[i][j]/D-I[i][j]+M[i][j]+M[j][i] for j in range(2)] for i in range(2)]
    B=[[B[i][j]-sum(t*t*h*(2*(-d,c)[i]*(-d,c)[j]-I[i][j])
               for t,h,(c,d) in zip(s,anis,ROT)) for j in range(2)] for i in range(2)]
    if off:
        O=matrix([off*t**3 for t in s])
        B=[[B[i][j]+O[i][j]+O[j][i] for j in range(2)] for i in range(2)]
    if costs!=None:
        K=sum(t*t*c for t,c in zip(s,costs))
        V=[[I[i][j]*K-B[i][j] for j in range(2)] for i in range(2)]
        assert S(0)<=V[0][0] and S(0)<=V[1][1] and S(0)<=det(V)
        assert P<=D**2
    X,Y,Z=B[0][0].approx(),B[0][1].approx(),B[1][1].approx()
    return ((P/D**2-1)/2).approx(),(X+Z+((X-Z)**2+4*Y**2)**.5)/2

def costs(W,R,K=None,H=(0,)*8,off=0):
    patterns=set()
    for a in labels().values():
        patterns.update(product(*(u|{0} for u in a)))
    assert all(tuple(j if i==a else 0 for i in range(3)) in patterns for a in range(3) for j in range(-7,8)) and len(patterns)==106
    shape=coeff=0
    vals={}
    for p in sorted(patterns):
        s=tuple(Q(W[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
        v,m=verify(s,R,None if K is None else [K[abs(j)] for j in p],[H[abs(j)] for j in p],off)
        if m and sum(q*q for q in s):
            r=m/float(sum(q*q for q in s))
            a=tuple(sorted(abs(j) for j in p))
            vals[a]=max(vals.get(a,0),r)
            coeff=max(r,coeff)
        shape=max(shape,v)
    print(len(patterns),shape,coeff)
    print(vals)

if __name__=='__main__':
    assert __debug__
    W=[0,2862,2730,995,0,0,2500,0]
    R=Q('.7501')
    K=[Q('.75012')]*8
    K[3]=Q('1.12312')
    assert 3*(Q(max(W),10**6)+R*Q(max(W),10**6)**2)<Q('.01')
    costs(W,R,K)
    gain=0
    floors=[318075,139144,50654,39851,21318,9030,8245]
    for i,p in enumerate(paths,1):
        if W[i]:
            t=Q(W[i],10**6)
            gain+=6*(Q(floors[i-1],10**9)*t-K[i]*mass(p)*t*t)
    print(float(gain),float(AG/(1+gain)))
    assert gain>Q('.00000409429') and AG/(1+gain)<Q('.471859721523')
