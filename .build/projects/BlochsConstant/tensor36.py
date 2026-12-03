"""Exact pullback Dirichlet pairings and weak correction subtraction."""
from itertools import product
from three_shear15 import S,SS,I,det
from upper29 import T
from tensor32 import entries

def mix(a,b,c,x,y,u,v):return a*x*u+b*(x*v+y*u)+c*y*v

def check():
    assert __debug__
    n=m=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(t*D[i][j] for t,D in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];a,b,c=entries(A);d=det(A)
        for x,y,u,v in product(range(-1,2),repeat=4):
            assert (mix(a,b,c,p*x+r*y,q*x+s*y,p*u+r*v,q*u+s*v)-d*(x*u+y*v)).sign()==0
            n+=1
        for rx,ry,ux,uy,x,y in product(range(-1,2),repeat=6):
            assert (mix(a,b,c,rx+ux,ry+uy,x,y)-mix(a,b,c,ux,uy,x,y)-mix(a-1,b,c-1,rx,ry,x,y)-rx*x-ry*y).sign()==0
            m+=1
    return {'face_cases':27,'pullback_pair_checks':n,'weak_subtraction_checks':m}
if __name__=='__main__':print(check())
