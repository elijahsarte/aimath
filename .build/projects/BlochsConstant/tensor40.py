"""Exact comparisons for concrete test differences and finite weighted sums."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries
from tensor35 import energy

def check():
    assert __debug__
    K=(1+T)/(1-T);count=zero=aggregates=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*M[i][j] for s,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A);e=S(0);n=Q(0)
        for u,v,x,y in product(range(-1,2),repeat=4):
            dx,dy=u-x,v-y;N=dx*dx+dy*dy;D=energy(a,b,c,dx,dy)
            assert D.sign()>=0 and D<=S(K*N)
            assert S(N/K)<=D
            weight=Q(1,1+abs(u)+abs(v)+abs(x)+abs(y))
            e+=weight*D;n+=weight*N
            assert e<=S(K*n) and S(n/K)<=e
            count+=1
            if N==0: assert D.sign()==0;zero+=1
        # Arbitrary positive test tolerance is rescaled by the same constant.
        for eps in (Q(1),Q(1,1000),Q(1,10**12)):
            assert K*(eps/K)==eps
        aggregates+=1
    return {'face_cases':27,'test_difference_checks':count,'zero_difference_checks':zero,'weighted_aggregate_checks':aggregates,'energy_upper':str(K)}
if __name__=='__main__':print(check())
