"""Exact inverse-metric forcing and completion-of-square checks."""
from itertools import product
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries

def energy(a,b,c,x,y):return a*x*x+2*b*x*y+c*y*y

def check():
    assert __debug__
    M=4*T*T/(1-T*T); n=0; m=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*D[i][j] for s,D in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A)
        assert (a*c-b*b-1).sign()==0 and S(0)<a
        assert S(0)<=a+c-2<=S(M)
        for r,s in product(range(-1,2),repeat=2):
            p=(a-1)*r+b*s;q=b*r+(c-1)*s;N=r*r+s*s
            z=c*p*p-2*b*p*q+a*q*q
            assert (z-(a+c-2)*N).sign()==0
            n+=1
            for u,v in product(range(-1,2),repeat=2):
                F=p*u+q*v; E=energy(a,b,c,u,v)
                C=energy(a,b,c,u+c*p-b*q,v-b*p+a*q)
                assert (C-E-2*F-z).sign()==0 and S(0)<=C
                assert S(0)<=E+2*F+M*N
                m+=1
    return {'face_cases':27,'inverse_norm_checks':n,'completion_checks':m,'trace_excess_upper':str(M)}
if __name__=='__main__':print(check())
