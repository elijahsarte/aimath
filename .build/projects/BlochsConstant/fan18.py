"""Exact shared interior ray for all three-axis affine wedges.
This checks finite Euclidean geometry, not the existence of global charts.
"""
from fractions import Fraction as Q
from itertools import product
from three_shear15 import S,I,SS,T,det
import json
# Six unit directions in cyclic order.
V=[(S(1),S(0)),(S(Q(1,2)),S(0,Q(1,2))),
   (S(Q(-1,2)),S(0,Q(1,2))),(S(-1),S(0)),
   (S(Q(-1,2)),S(0,Q(-1,2))),(S(Q(1,2)),S(0,Q(-1,2)))]

def av(A,v):return tuple(sum(A[i][j]*v[j] for j in range(2)) for i in range(2))
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def check():
    count=0; lo=2.;hi=0.
    for j in range(6):
        a,b=V[j],V[(j+1)%6];w=tuple(x+y for x,y in zip(a,b))
        for signs in product((-1,0,1),repeat=3):
            A=[[I[i][k]+T*sum(s*M[i][k] for s,M in zip(signs,SS)) for k in range(2)] for i in range(2)]
            x,y=av(A,a),av(A,b);d=cross(x,y);assert S(0)<d and S(0)<det(A)
            p,q=cross(w,y)/d,cross(x,w)/d
            assert S(Q(999,1000))<=p<=S(Q(1001,1000))
            assert S(Q(999,1000))<=q<=S(Q(1001,1000))
            assert p+q<S(3)
            assert (p*x[0]+q*y[0]-w[0]).sign()==0 and (p*x[1]+q*y[1]-w[1]).sign()==0
            lo=min(lo,p.approx(),q.approx());hi=max(hi,p.approx(),q.approx());count+=1
    assert count==162
    return {'wedges':count,'matrix_pairs_per_six_wedges':6*27*27,'barycentric_min':lo,'barycentric_max':hi,'ray_scale':'1/(3*(n+1))'}
if __name__=='__main__':print(json.dumps(check(),indent=2))
