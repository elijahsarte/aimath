"""Exact residual decompositions for admissible test directions."""
from itertools import product
from three_shear15 import S, SS, I
from upper29 import T
from tensor32 import entries
from tensor35 import energy

def check():
    assert __debug__
    count=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(s*D[i][j] for s,D in zip(signs,SS)) for j in range(2)] for i in range(2)]
        a,b,c=entries(A)
        for r,s,u,v in product(range(-1,2),repeat=4):
            p=(a-1)*r+b*s;q=b*r+(c-1)*s
            # Choose test perpendicular to the residual flux, so its weak equation holds.
            x=-(b*u+c*v+q);y=a*u+b*v+p
            assert ((a*u+b*v+p)*x+(b*u+c*v+q)*y).sign()==0
            dx=u-x;dy=v-y
            E=energy(a,b,c,u,v);W=(a+c-2)*(r*r+s*s);D=energy(a,b,c,dx,dy)
            M=a*u*dx+b*(u*dy+v*dx)+c*v*dy;F=p*dx+q*dy
            R=E+p*u+q*v
            assert (R-M-F).sign()==0 and (2*(E+W)*D-R*R).sign()>=0
            count+=1
            if R.sign()==0:zero+=1
    return {'face_cases':27,'weak_residual_decompositions':count,'zero_residual_cases':zero}
if __name__=='__main__':print(check())
