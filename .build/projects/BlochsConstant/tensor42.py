"""Exact facewise transport followed by reference subtraction, including zero tests."""
from itertools import product
from three_shear15 import SS,I,det
from upper29 import T
from tensor32 import entries
from tensor36 import mix

def check():
    assert __debug__
    count=energy=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(t*M[i][j] for t,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];a,b,c=entries(A);d=det(A)
        for x,y in product(range(-1,2),repeat=2):
            X,Y=p*x+r*y,q*x+s*y
            assert (mix(a,b,c,X,Y,X,Y)-d*(x*x+y*y)).sign()==0
            energy+=1
            for g,h,rx,ry in product(range(-1,2),repeat=4):
                U,V=p*g+r*h-rx,q*g+s*h-ry
                actual=mix(a,b,c,U,V,X,Y)+mix(a-1,b,c-1,rx,ry,X,Y)
                expected=d*(g*x+h*y)-rx*X-ry*Y
                assert (actual-expected).sign()==0
                count+=1
                if x==y==0:
                    assert actual.sign()==0;zero+=1
    return {'face_cases':27,'transport_subtraction_checks':count,'test_energy_checks':energy,'zero_test_checks':zero}
if __name__=='__main__':print(check())
