"""A seven touching a negative five, at order 23."""
from itertools import product
from fractions import Fraction as F
from seven import det,minor,blocks,RECORD,ceiling
from lone import data as pair_data


def data(t):
    assert t==75
    return ([[23,7,-5],[7,23,-1],[-5,-1,23]],
            [x+(y,) for x in pair_data(7)[1] for y in (-5,-1,3)],None)


def bounds():
    A,X,_=data(75)
    n=3
    B=[[x-1 for x in row] for row in A]
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    assert all(det([row[:k] for row in B[:k]])>0 for k in range(1,n+1))
    d=det(B)
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    r=[719,719,507]
    u=min(q([1000*a-b for a,b in zip(x,r)]) for x in X)
    v=q(r)+1000000*sum(map(sum,T))
    upper=det(A)*blocks(16)[0][0]
    result=[]
    for j in (1,0):
        upper=max(400*upper,max(h*d*max(0,1-(w*u-v)/(n*d*1000000))**n
                   for h,w,p in blocks(20-2*j)))
        result.append(upper)
    D=RECORD**2
    lower,high=result
    assert 380*lower<D and 69*(529-69)**22<22**22*D
    z=F(84,69)
    cap=(F(9,10)-z/40)*high+(36+8*z-z*z/4)*lower
    print(ceiling(400*lower),ceiling(high),ceiling(cap))
    assert cap<D


if __name__=='__main__':
    bounds()
