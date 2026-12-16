"""OpenAI Codex. Sharper constants retaining the signs of opposing path losses."""
from fractions import Fraction as F
from math import prod
from lift_euler import bounds
from lift_variations import Cap


def check():
    a=F('1.825')/1024
    assert bounds(a)[1]<F(1,8)
    assert 1/(1-8*a)-4*a-39*a*a < F('1.008')
    assert 1/F('1.475') < F('.68')
    assert F('.125')/F('1.475')**2 < F('.058')
    assert F('2.125')/F('1.475')/F('1.999')+F('.125')**2/F('1.475')**3 < F('.73')
    B=Cap(F('.68'),F('.058'),F('.73')) * Cap(F('1.008'),F('.008'),F('.008')) * F('2.001')
    assert B.m<F('1.38') and B.i<F('.13') and B.r<F('1.5')
    assert 3*F('1.38')**2<8 and 4*F('1.38')<6
    assert F('.13')**2/2<F('.01')
    # mean missing-cut probabilities and Markov bounds
    for t,mu,w in [(45,60,16),(189,28,8)]:
        ratio=(1+F(w-1,mu))**4/w
        assert (200*t**3)**4 * ratio**t < 1
        assert F(t+1,t)**12*ratio < 1
    A=prod(1-F(3,4)*F(2*l,10+l)**2 for l in range(10))
    assert A>F(1,128) and A<F(1,64)
    assert 200*381**3*16 < 2**38 and F(382,381)**30 < 2
    for s,c,thresh,lam,b,m in [(15,16,F(1,2),F('2.5'),5,F('6.25')),
                                (63,8,F(1,2),F('2.5'),5,F('6.25')),
                                (127,1,F(1,5),F('5.3'),8,13)]:
        assert 1/(thresh-F(1,s)) < lam
        assert 1+lam+F('.02')+F('1.5')*F(5,9)+F('.13')*3<b
        assert 2*(lam+F('.02'))*F(5,9)<9
        assert 1+4*lam**2+F('.04')+F('3.1')**2+F('.16')<m**2
        assert 3*lam<2*m and 4<m
        q=F('2.001')/((2-F(1,c))*s)
        assert F('.863')**3 + 2*q/(1-q)<1
        odds=b*q+(m*q)**3/(1-(m*q)**2)
        evens=(m*q)**2/(1-(m*q)**2)
        loss=2*(odds + 2*(q*evens+q*q*odds)/(1-q*q))
        assert loss < F('.96')
        print(s,float(loss))


if __name__=='__main__':
    check()
