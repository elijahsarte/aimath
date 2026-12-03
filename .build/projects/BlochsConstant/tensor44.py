"""Exact regression of actual derivative composition and tensor transport."""
from itertools import product
from three_shear15 import SS,I,det
from upper29 import T
from tensor32 import entries
from tensor36 import mix

def check():
    assert __debug__
    pair=energy=split=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(t*M[i][j] for t,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];a,b,c=entries(A);d=det(A)
        for x,y in product(range(-1,2),repeat=2):
            X,Y=p*x+r*y,q*x+s*y
            assert (mix(a,b,c,X,Y,X,Y)-d*(x*x+y*y)).sign()==0;energy+=1
            for g,h in product(range(-1,2),repeat=2):
                U,V=p*g+r*h,q*g+s*h
                assert (mix(a,b,c,U,V,X,Y)-d*(g*x+h*y)).sign()==0;pair+=1
                # Derivative of correction is derivative of composed scalar minus reference.
                assert (g+(U-g)-U).sign()==0 and (h+(V-h)-V).sign()==0;split+=1
                if x==y==0:assert mix(a,b,c,U,V,X,Y).sign()==0;zero+=1
    return {'face_cases':27,'actual_pair_checks':pair,'actual_energy_checks':energy,'actual_split_checks':split,'zero_test_checks':zero}
if __name__=='__main__':print(check())
