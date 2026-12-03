"""Exact domination checks on all three-axis face tensors."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries
from tensor35 import energy

def check():
    assert __debug__
    mixed=forcing=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*M[i][j] for s,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A)
        for x,y,u,v in product(range(-1,2),repeat=4):
            E=energy(a,b,c,x,y);D=energy(a,b,c,u,v)
            M=a*x*u+b*(x*v+y*u)+c*y*v
            F=(a-1)*x*u+b*(x*v+y*u)+(c-1)*y*v
            W=(a+c-2)*(x*x+y*y)
            assert (E+D-2*M).sign()>=0 and (E+D+2*M).sign()>=0
            assert (W+D-2*F).sign()>=0 and (W+D+2*F).sign()>=0
            mixed+=1;forcing+=1
            if u==v==0:
                assert M.sign()==0 and F.sign()==0;zero+=1
    return {'face_cases':27,'mixed_domination_checks':mixed,'forcing_domination_checks':forcing,'zero_test_checks':zero}
if __name__=='__main__':print(check())
