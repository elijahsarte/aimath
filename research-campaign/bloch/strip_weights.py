"""Anisotropic deformation size by strip index."""
from strip_cover import labels,paths,Q
from edge_mass import mass
from shells import product,matrix,AG,remainder,S
from three_shear15 import I,EDGES,det
def check(s):
    M=matrix(s)
    A=[[I[i][j]+M[i][j] for j in range(2)] for i in range(2)]
    D=det(A)
    assert D.sign()>0
    P=S(1)
    for v in EDGES:
        P=P*sum(sum(A[i][j]*v[j] for j in range(2))**2 for i in range(2))
    return (P/D**2-1)/2
W=[0,1175,856,360,735,567,1304,1170]
def costs():
    patterns=set()
    for a in labels().values():
        patterns.update(product(*(u|{0} for u in a)))
    assert all(tuple(j if i==a else 0 for i in range(3)) in patterns for a in range(3) for j in range(-7,8))
    shape=S(0)
    for p in sorted(patterns):
        s=tuple(Q(W[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
        shape=max(shape,check(s))
        remainder(s,Q(1),sum(t*t for t in s)*Q('1.001'))
    assert len(patterns)==106 and shape<=S(Q('.000000841153'))
    print(len(patterns),shape.approx()*10**6)
if __name__=='__main__':
    costs()
    lower=[318075,139144,50654,39851,21318,9030,8245]
    gain=-Q('.000000841153')
    for p,v,l in zip(paths,W[1:],lower,strict=True):
        t=Q(v,10**6)
        gain+=6*(Q(l,10**9)*t-Q('1.001')*mass(p)*t*t)
    print('gain',float(gain),'upper',float(AG/(1+gain)))
    assert gain>Q('.000001718414') and AG/(1+gain)<Q('.471860842601')
