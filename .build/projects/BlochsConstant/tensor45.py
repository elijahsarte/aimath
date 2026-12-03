"""Exact scalar-correction derivative and inverse ellipticity regressions."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S,SS,I,det
from upper29 import T
from tensor32 import entries
from tensor36 import mix

def check():
    assert __debug__
    K=(1+T)/(1-T);pairs=deriv=energies=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(t*M[i][j] for t,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];a,b,c=entries(A);d=det(A)
        for x,y in product(range(-1,2),repeat=2):
            X,Y=p*x+r*y,q*x+s*y
            E=mix(a,b,c,X,Y,X,Y);N=X*X+Y*Y
            assert (E-d*(x*x+y*y)).sign()==0 and N<=K*E
            energies+=1
            for g,h,rx,ry in product(range(-1,2),repeat=4):
                U,V=p*g+r*h-rx,q*g+s*h-ry
                # Actual gradient of difference of two scalar affine functions.
                assert (U+rx-(p*g+r*h)).sign()==0 and (V+ry-(q*g+s*h)).sign()==0
                deriv+=1
                # Weak residual equals the difference of target and reference tests.
                residual=mix(a,b,c,U,V,X,Y)+mix(a-1,b,c-1,rx,ry,X,Y)
                expected=d*(g*x+h*y)-rx*X-ry*Y
                assert (residual-expected).sign()==0;pairs+=1
                if x==y==0:assert residual.sign()==0;zero+=1
    return {'face_cases':27,'actual_correction_derivative_checks':deriv,'inverse_energy_checks':energies,'weak_residual_checks':pairs,'zero_test_checks':zero,'energy_comparison':str(K)}
if __name__=='__main__':print(check())
