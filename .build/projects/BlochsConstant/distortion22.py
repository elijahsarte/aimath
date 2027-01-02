"""Exact all-face complex-linear/antilinear coefficient bound for t15."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S,SS,I,T,det
import json

def check():
    assert __debug__
    mx=S(0);n=0
    for signs in product((-1,0,1),repeat=3):
        M=[[sum(s*A[i][j] for s,A in zip(signs,SS)) for j in range(2)] for i in range(2)]
        assert (M[0][0]+M[1][1]).sign()==0
        # The complex linear coefficient of I+tM has real part 1.
        # The squared modulus of its antilinear coefficient is t^2*beta2.
        beta2=((M[0][0]-M[1][1])**2+(M[1][0]+M[0][1])**2)/4
        assert S(0)<=beta2<=1
        if mx<beta2:mx=beta2
        A=[[I[i][j]+T*M[i][j] for j in range(2)] for i in range(2)]
        assert S(0)<det(A);n+=1
    assert mx.a==1 and mx.b==0 and 0<T<1
    K=(1+T)/(1-T)
    assert K<Q('1.000329')
    return {'face_cases':n,'max_antilinear_squared_coefficient':str(mx.a),'beltrami_upper':str(T),'dilatation_upper':str(K),'dilatation_decimal_upper':'1.000329'}
if __name__=='__main__':print(json.dumps(check(),indent=2))
