"""OpenAI Codex. Exact bounds with interleaved pairs of cuts."""
from fractions import Fraction as F
from math import prod
from lift_euler import bounds
from lift_variations import Cap


def check():
    x=F(1,2560)
    a=F('1.825')*x
    assert bounds(a)[1] < F('.05')
    m=1/(1-8*a)-4*a-39*a*a
    assert m < F('1.004')
    assert 1/F('1.55') < F('.65')
    assert F('.05')/F('1.55')**2 < F('.023')
    assert F('2.05')/F('1.55')/(2-x)+F('.05')**2/F('1.55')**3 < F('.68')
    B=Cap(F('.65'),F('.023'),F('.68')) * Cap(F('1.004'),F('.004'),F('.004')) * (2+x)
    assert B.m<F('1.31') and B.i<F('.06') and B.r<F('1.4')
    # Markov at 16 for missing cuts
    assert F(3,2)**3 < 4
    assert 4*117**3*50 < 2**39 and F(118,117)**12 < 2
    # alternating pairs of cuts
    A=prod(1-F(3,4)*F(2*l,10+l)**2 for l in range(10))
    assert A>F(1,128) and A< F(1,64)
    assert 4*477**3*50*16 < 2**47 and F(478,477)**30 < 2
    for s,threshold,lam,k,c in [(39,F(1,2),F('2.2'),F('3.5'),6),
                                  (159,F(1,5),F('5.2'),F('8.2'),13)]:
        assert 1/(threshold-F(1,s)) < lam
        assert lam*(1+F(5,9))+F(1,50) < k
        assert lam**2*(1+F(10,9))+F(1,50)<k**2 and 3*lam<2*k
        assert 1+k+F('1.4')*F(5,9)+F('.06')*4 < c
        assert 2*k*F(5,9)<16
        assert 1+2*k**2+9+F(".01")*16<c**2
        assert 3*F("1.31")<4
        tau=(2+x)/s
        T=tau/(1-tau)
        assert 2*T<F('.175')
        assert 2*(1+2*T)*c*tau/(1-c*tau)<F('.99')
        print(s,c,float(2*(1+2*T)*c*tau/(1-c*tau)))


if __name__=='__main__':
    check()
