"""Exact first-row obstructions. The planted lower polynomial saturates
the row at p by positive phase aligned with the leftover reciprocal."""
from fractions import Fraction as Q
from lifting import D

def test(p,eps):
    alpha=1-5*eps**2
    assert 0<eps< Q(1,10)
    assert alpha<1-4*eps**2
    assert 1+alpha>2*eps
    # Cost using only 1+alpha instead of |psi_1|.
    u,v,w=[D(p-1,p-1-i,1) for i in range(1,4)]
    if p==3: w=1
    target=D(p,p-1,1)
    assert target==2*u+v
    assert u*(1+alpha)+v*alpha+w*eps>target
    assert u+v<=9*w
    assert w*eps>5*(u+v)*eps**2

if __name__=='__main__':
    for p in range(3,301):
        for e in (Q(1,100),Q(1,200),Q(1,1000)):
            test(p,e)
    print('894 first-row obstructions')
