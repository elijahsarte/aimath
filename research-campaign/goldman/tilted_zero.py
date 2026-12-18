"""OpenAI Codex. Rational budgets for one displaced zero."""
from fractions import Fraction as Q

def check():
    # Internal radius includes room for dilation.
    h=Q(2,10**6) # upper bound on p*a
    a=h/2
    gain=1+3*a/2
    assert 2-gain>0 and gain/(2-gain)<Q(1001,1000)
    assert Q(1001,1000)<(Q(101,100)-a/2)**2
    assert (1-2*a)/(1+a/2)>Q(9,10)
    assert (1+a)**2*10<16
    assert Q(1001,1000)/3<1
    # The implicit change of radius.
    lo=Q(99,100);hi=Q(101,100)
    assert (1-a)**2-4*a>lo and 1+a*a+2*a+4*a<hi
    assert hi*Q(9,10)**2<(1-a)**2
    assert lo*Q(11,10)**2>1+16*a*Q(11,10)
    assert (1+16*a*Q(11,10))/lo<Q(11,10)
    assert (1-a)**2/Q(11,10)>Q(85,100)
    slope=Q(85,100)
    assert hi*Q(11,10)/Q(9,10)**2<Q(14,10)
    assert Q(11,10)/slope<2
    kk=Q(14,10)
    assert (4*kk+2*kk+1)/slope<12
    assert (4*kk+4*kk)/slope<14
    alpha=1+2*a*16*Q(11,10)
    assert alpha*2+Q(11,10)**2<5 and alpha*2<4
    assert alpha*12+4*(Q(11,10)+32*a)<40
    assert alpha*14+8*a<50
    assert (4*kk+2)/slope<10
    assert alpha*10+8*Q(11,10)+128*a<40
    # Trace and derivative estimates.
    assert 10+8*40*6*a<50 and 8+4*180*a<10
    rt=Q(3,2)
    assert 4*100+rt*(196+30)<800 and 4*10+rt*8<60
    assert 8*30+rt*800+20<2000 and 8*8+rt*60<200
    assert 1-2000*a>Q(9,10)
    assert Q(200**2,4*50000)==Q(1,5)
    assert (1-a)**2*Q(7,20)>Q(3,10)
    # Coefficient comparisons with p>=2 and |g_2|<=4.
    T=Q(101,100)
    L=Q(4,5)
    c=Q(5,4)
    err=h*(c*T*T+Q(1,8)+2)
    assert (1+a*a)*L+err<1-2*T*h and L-err>Q(1,2)
    assert c*T*T+Q(1,8)<2
    assert L*(2-L)-T*T/4-Q(1,8)>Q(1,2)
    assert Q(3,10)-Q(1,10)-2*a*a>0
    assert 1/(4*h)>8+(25000+Q(5,2))/4
    print('tilted zero budgets passed', h, h/2)

if __name__=='__main__':
    assert __debug__
    check()
