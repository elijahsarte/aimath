"""Exact raw antilinear support and localized reference checks."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S,SS,I,mm,det
from upper29 import T
from tensor32 import entries
from tensor36 import mix

def check():
    assert __debug__
    M=4*T*T/(1-T*T);faces=0;conformal=0;support=0;zero=0;nonzero=0
    mats=[[[I[i][j]+T*sum(s*B[i][j] for s,B in zip(signs,SS)) for j in range(2)] for i in range(2)] for signs in product((-1,0,1),repeat=3)]
    for A in mats:
        faces+=1;p,q=A[0];r,s=A[1];a,b,c=entries(A)
        zz=(p-s).sign()==0 and (r+q).sign()==0
        assert zz==((a-1).sign()==0 and b.sign()==0 and (c-1).sign()==0)
        for x,y in product(range(-1,2),repeat=2):
            N=x*x+y*y;W=(a+c-2)*N
            for L in (N,0,100):
                if zz or L==N:
                    assert W.sign()>=0 and (M*L-W).sign()>=0;support+=1
            for u,v in product(range(-1,2),repeat=2):
                F=mix(a-1,b,c-1,x,y,u,v)
                if zz:assert F.sign()==0;zero+=1
                else:nonzero+=1
    for x,y in product(range(-5,6),repeat=2):
        if x==y==0:continue
        A=[[S(x),S(-y)],[S(y),S(x)]];a,b,c=entries(A)
        assert (a-1).sign()==0 and b.sign()==0 and (c-1).sign()==0;conformal+=1
    return {'face_cases':faces,'conformal_matrix_checks':conformal,'support_checks':support,'zero_forcing_checks':zero,'nonconformal_pairings':nonzero,'trace_excess_upper':str(M)}
if __name__=='__main__':print(check())
