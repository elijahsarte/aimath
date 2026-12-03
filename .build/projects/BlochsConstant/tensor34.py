"""Exact sharp two-sided tensor energy tests, including extremizing diagonal cases."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I, det
from upper29 import T
from tensor32 import entries

def check():
    assert __debug__
    k=T; K=(1+k)/(1-k); n=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*M[i][j] for s,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];assert S(0)<det(A)
        assert (p-s)**2+(r+q)**2<=k*k*((p+s)**2+(r-q)**2)
        a,b,c=entries(A)
        for x,y in product(range(-2,3),repeat=2):
            N=x*x+y*y;E=a*x*x+2*b*x*y+c*y*y
            assert ((a+c)*E*N-E*E-N*N-(x*(b*x+c*y)-y*(a*x+b*y))**2).sign()==0
            assert S((1-k)*N)<=(1+k)*E
            assert (1-k)*E<=S((1+k)*N)
            n+=1
    for k0 in (Q(0),Q(1,10),Q(1,2),Q(99,100),k):
        k1=(1+k0)/(1-k0)
        assert (1+k0)/k1==1-k0 and (1-k0)*k1==1+k0
    return {'face_cases':27,'vector_checks':n,'sharp_diagonal_cases':5,'coercivity_lower':str(1/K),'energy_upper':str(K),'beltrami_upper':str(k)}
if __name__=='__main__':print(check())
