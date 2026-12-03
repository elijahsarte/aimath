"""Exact finite checks of mixed and weighted forcing Cauchy inequalities."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries
from tensor35 import energy

def check():
    assert __debug__
    mixed=force=error=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*D[i][j] for s,D in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A)
        for x,y,u,v in product(range(-1,2),repeat=4):
            E=energy(a,b,c,x,y);D=energy(a,b,c,u,v)
            M=a*x*u+b*(x*v+y*u)+c*y*v
            F=(a-1)*x*u+b*(x*v+y*u)+(c-1)*y*v
            W=(a+c-2)*(x*x+y*y)
            assert (E*D-M*M).sign()>=0
            assert (W*D-F*F).sign()>=0
            assert (2*(E+W)*D-(M+F)*(M+F)).sign()>=0
            mixed+=1;force+=1;error+=1
            if u==v==0:
                assert M.sign()==F.sign()==0;zero+=1
    return {'face_cases':27,'mixed_checks':mixed,'weighted_forcing_checks':force,'weak_error_checks':error,'zero_energy_cases':zero}
if __name__=='__main__':print(check())
