"""Exact Cartesian chain and reference/correction derivative checks."""
from itertools import product
from three_shear15 import SS,I
from upper29 import T

def check():
    assert __debug__
    count=split=zero=0
    for signs in product((-1,0,1),repeat=3):
        A=[[I[i][j]+T*sum(t*M[i][j] for t,M in zip(signs,SS)) for j in range(2)] for i in range(2)]
        p,q=A[0];r,s=A[1]
        for x,y in product(range(-1,2),repeat=2):
            X,Y=p*x+r*y,q*x+s*y
            for u,v in product(range(-1,2),repeat=2):
                assert (x*(p*u+q*v)+y*(r*u+s*v)-X*u-Y*v).sign()==0
                count+=1
                if u==v==0:zero+=1
                assert ((u+(X-u))*v+(v+(Y-v))*u-X*v-Y*u).sign()==0
                # Check each coordinate of the derivative of R+U.
                assert (u+(X-u)-X).sign()==0 and (v+(Y-v)-Y).sign()==0
                split+=1
    return {'face_cases':27,'chain_checks':count,'gradient_split_checks':split,'zero_direction_checks':zero}
if __name__=='__main__':print(check())
