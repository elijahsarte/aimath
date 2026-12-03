"""Exact support-localization and saturation of the weighted forcing bound."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries
from tensor35 import energy

def check():
    assert __debug__
    n=m=h=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*D[i][j] for s,D in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A)
        for r,s in product(range(-1,2),repeat=2):
            p=(a-1)*r+b*s;q=b*r+(c-1)*s
            # Extremizing correction is -T^{-1}(T-I)r.
            u=-c*p+b*q;v=b*p-a*q;E=energy(a,b,c,u,v);F=p*u+q*v;W=(a+c-2)*(r*r+s*s)
            assert (E+F).sign()==0 and (E-W).sign()==0
            n+=1
            for x,y in product(range(-1,2),repeat=2):
                f=p*x+q*y
                # On conformal pieces the reference can be arbitrarily changed.
                if (a-1).sign()==0 and b.sign()==0 and (c-1).sign()==0:
                    assert f.sign()==0 and ((a-1)*x+b*y).sign()==0 and (b*x+(c-1)*y).sign()==0
                    m+=1
    for p,r in product(range(-4,5),repeat=2):
        if p==r==0:continue
        a,b,c=entries([[S(p),S(-r)],[S(r),S(p)]])
        assert (a-1).sign()==0 and b.sign()==0 and (c-1).sign()==0
        h+=1
    return {'face_cases':27,'weighted_saturation_checks':n,'identity_support_checks':m,'conformal_matrix_checks':h}
if __name__=='__main__':print(check())
