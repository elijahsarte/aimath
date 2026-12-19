"""OpenAI Codex. Rational audits of the contour filter and coefficient costs."""
from fractions import Fraction as Q
from math import comb
from separated_powers import h
from separated_poly import supply

def test():
    t=Q(11,20)
    assert t**9*Q(25,16)**25*Q(7,16)**7<1
    d=Q(61,25)
    z=(d-1/t)**2
    assert d>1/t and 1+z+z*z/2>1/(1-t*t)
    assert d*d<6 and d+2<5
    peak=Q(40,3)
    inverse=Q(10,9)**2
    assert 16*100*(Q(8,5)-1)*inverse<1405
    assert 16*peak**2*(Q(6,5)-3*peak/50)*inverse<1405
    assert Q(8,5)*inverse<2
    # Adjacent growth at p=896 raised to the 32nd power.
    assert (120*896)*1405**84<2**896
    assert Q(897,896)**32*1405**3<2**32
    assert (20*2048**4)*1405**192>2**2048
    rows=columns=convolutions=0
    for p in range(2,201):
        m=3*p//16
        q=3*p//8
        assert q<=2*m+1 and q+m<p
        assert 4*p**5*supply(p)**2>=16**p
        for i in range(1,q+m+1):
            assert comb(2*p,p-i)*20**i>=comb(2*p,p)*11**i
            columns+=1
        for j in range(1,q+1):
            s=h(j,p)+Q(h(j,p+1),2*p)
            assert s*s*p**3<=9*j*j*4**(p+j)
            rows+=1
        # Coefficients in B(w)/B(w), factoring out the common power.
        for k in range(q):
            if not m:continue
            assert sum((-1)**(k-i)*comb(m,i)*comb(m+k-i-1,k-i)
                       for i in range(min(k,m)+1))==int(k==0)
            convolutions+=1
    print('filter columns, cost comparisons, convolution checks',columns,rows,convolutions)

if __name__=='__main__':
    assert __debug__
    test()
