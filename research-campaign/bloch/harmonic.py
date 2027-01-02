"""Orthogonal constant and first-harmonic Green loss over second faces."""
from adaptive import Q, AG
from math import isqrt


def up(x):
    d=10**12
    y=Q(isqrt(x.numerator*d*d//x.denominator)+1,d)
    assert y*y>=x
    return y


def saving():
    assert __debug__
    k0,k1=Q('5.098'),Q('5.099')
    C=Q('2.259')
    assert (2*k0-5)**2<27<(2*k1-5)**2 and k1<C*C
    R,r,h=Q('.5'),Q('.233'),Q('.69')
    assert 0<r<R<h<1 and 1+r*r>2*C*r
    D=1+k1+k1*k1
    assert 3*k0>D*h*h
    alpha=(k0-1)**2/(2*C*D)
    u=3*k1/(1+k0+k0*k0)
    beta=1/u-u
    # Circumradius enclosure and second crossing
    s=Q('.61')
    assert (1+s*s)**2<k0*s*s
    A,B=k1+2,k1-1
    assert k1*(A*A+B*B-(k0+2)*(k0-1))/(1+2*k0)**2 < Q(25,16)
    assert 12*Q('1.733')*s*s<10*Q('3.14')*R*R and Q('1.733')**2>3
    f2=9*(r/R)**6
    def err(j):
        return up(f2*(r/h)**(2*j)/(h*h*(j+1)*(1-(r/h)**2)))
    m=alpha-err(3)
    l=beta*r/2-err(2)-err(4)
    assert min(m,l)>0
    loss=3*r*r*(m*m/(1+f2)+l*l/(1+2*f2))
    print('moments and saving',float(m),float(l),float(loss))
    assert loss>Q('.005019')
    return loss


if __name__=='__main__':
    loss=saving()
    cost=Q('1.05306196')-loss
    t=Q('.00046417')
    gain=Q('.002022')*t-(cost+Q(9,8))*t*t
    print('gain and upper',float(gain),float(AG/(1+gain)))
    assert AG/(1+gain)<Q('.471861431508')
