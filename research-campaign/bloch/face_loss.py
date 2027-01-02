"""A strict Green remainder saving inside six second-layer faces."""
from adaptive import Q, AG


def saving():
    assert __debug__
    k0,k1=Q('5.098'),Q('5.099')
    C=Q('2.259')
    assert (2*k0-5)**2<27<(2*k1-5)**2 and k1<C*C
    R,r,h=Q('.23'),Q('.14'),Q('.68')
    assert 0<r<R<h<1 and 1+R*R>2*C*R
    D=1+k1+k1*k1
    assert 3*k0>D*h*h
    alpha=(k0-1)**2/(2*C*D)
    # 3 sqrt(3) / (pi R^2) < 32
    assert 27<(32*Q('3.14')*R*R)**2
    f2=31*(r/R)**6
    a2=r**6/(4*h**8*(1-(r/h)**2))
    m=Q('.104')
    assert alpha>m and (alpha-m)**2>=f2*a2
    loss=3*r*r*m*m/(1+f2)
    print('Green saving',float(loss))
    assert loss>Q('.00024')
    return loss


if __name__=='__main__':
    loss=saving()
    cost=Q('1.05306196')-loss
    t=Q('.00046417')
    gain=Q('.002022')*t-(cost+Q(9,8))*t*t
    print('gain and upper',float(gain),float(AG/(1+gain)))
    assert AG/(1+gain)<Q('.471861431994')
