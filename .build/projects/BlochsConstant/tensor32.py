"""Exact regression of conformal postcomposition invariance on all face matrices."""
from itertools import product
from three_shear15 import S, SS, I, mm, det
from upper29 import T

def entries(A):
    p,q=A[0];r,s=A[1];d=det(A);assert S(0)<d
    return ((s*s+q*q)/d,-(s*r+q*p)/d,(r*r+p*p)/d)

def check():
    assert __debug__
    n=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*M[i][j] for s,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        for a,b in [(1,0),(0,1),(3,4),(-2,1),(S(0,1),S(1,1)),(-1,-2)]:
            a,b=S(a),S(b)
            B=mm([[a,-b],[b,a]],A)
            assert (det(B)-(a*a+b*b)*det(A)).sign()==0
            assert all((x-y).sign()==0 for x,y in zip(entries(A),entries(B)))
            n+=1
    return {'face_cases':27,'similarity_cases_per_face':6,'exact_tensor_equalities':n*3,'matrix_pairs':n}
if __name__=='__main__': print(check())
