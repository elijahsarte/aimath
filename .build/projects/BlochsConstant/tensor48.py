"""Exact algebraic regression checks for reference gradient and annular support."""
from fractions import Fraction as Q
from itertools import product
from tensor47 import check as oldcheck
from three_shear15 import S,SS,I,mm,det
from upper29 import T
from tensor32 import entries

def check():
    assert __debug__
    grad=0;cut=0;support=0;zero=0
    M=4*T*T/(1-T*T)
    for x,y in product(range(-4,5),repeat=2):
        x,y=Q(x,4),Q(y,4);s=x*x+y*y
        if s:
            gx,gy=-x/s,-y/s
            assert gx*gx+gy*gy==1/s;grad+=1
        for d in map(Q,['1/10','23/100','467/2000','1/2','1']):
            L=1/max(d*d,s);A=L if s>=d*d else Q(0)
            assert 0<=A<=L<=1/(d*d)
            if s>=d*d:assert A==1/s
            else:assert A==0;zero+=1
            cut+=1
            for signs in product((-1,0,1),repeat=3):
                B=[[I[i][j]+T*sum(sg*E[i][j] for sg,E in zip(signs,SS)) for j in range(2)] for i in range(2)]
                a,b,c=entries(B);identity=(a-1).sign()==0 and b.sign()==0 and (c-1).sign()==0
                if identity or s>=d*d:
                    N=1/s if s else Q(0);W=(a+c-2)*N
                    assert W.sign()>=0 and (M*A-W).sign()>=0;support+=1
    return {'reference_gradient_checks':grad,'cutoff_checks':cut,'zero_core_checks':zero,'supported_weight_checks':support}
if __name__=='__main__':print(check())
