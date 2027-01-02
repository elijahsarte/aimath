"""Exact Q(sqrt(3)) tests of positivity, trace, and coercivity of actual face tensors."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I, det
from upper29 import T
from tensor32 import entries

def check():
    assert __debug__
    k=T; trace_cap=2*(1+k*k)/(1-k*k)
    n=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*M[i][j] for s,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1];d=det(A)
        assert S(0)<d
        assert (p-s)**2+(r+q)**2 <= k*k*((p+s)**2+(r-q)**2)
        a,b,c=entries(A)
        assert S(0)<a and (a*c-b*b-1).sign()==0
        assert a+c<=trace_cap
        for x,y in product(range(-2,3),repeat=2):
            E=a*x*x+2*b*x*y+c*y*y
            assert S(0)<=E
            assert ((a+c)*E-(x*x+y*y)-(a*x+b*y)**2-(b*x+c*y)**2).sign()==0
            assert S(x*x+y*y)<=trace_cap*E
            n+=1
    return {'face_cases':27,'vector_checks':n,'trace_upper':str(trace_cap),'coercivity_lower':str(1/trace_cap),'beltrami_upper':str(k)}
if __name__=='__main__':print(check())
