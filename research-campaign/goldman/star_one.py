"""OpenAI Codex. Exact scalar identities for one missing order at large p."""
from fractions import Fraction as Q
from math import comb

def check():
    coeff=slack=0
    for p in [2,3,7,17,67,127,257,1024]:
        for m in range(1,161):
            N=comb(2*p+m-1,m)
            A=Q(comb(2*p+m,m+1),2*p*N)
            B=Q(comb(2*p+m-2,m-1),2*p*N)
            mu=Q((p-1)*m*(2*p+m),p*(m+1)*(2*p+m-1))
            assert A+B==1-mu
            assert A==Q(2*p+m,2*p*(m+1)) and B==Q(m,2*p*(2*p+m-1))
            assert 0<mu<1 and B<=Q(1,2*p)
            v=Q(m,2*p+m)
            assert 1/(2*p*v)==Q(1,m)+Q(1,2*p)
            coeff+=1
            for x in [-200,-1,0,1,200]:
                for y in [-170,0,170]:
                    for s in [Q(0),Q(1,2),Q(1),Q(101,100)]:
                        d=1+Q(x*x+y*y,(2*p)**2)
                        a,b=d-s*x,-s*y
                        c,e=mu*x,mu*y
                        assert a*e-b*c==d*mu*y
                        assert (a*a+b*b)*(c*c+e*e)-(a*c+b*e)**2==(d*mu*y)**2
                        assert d-A*x-B*x==(d-x)+mu*x
                        assert -A*y+B*y==(-1+mu+2*B)*y
                        slack+=1
    fixed=0
    for m in range(1,161):
        # First derivative at s=1 of 1-st + mu*t - s^m + t*s^(m+1)/(m+1)
        for t in [-200,-7,0,1,31,200]:
            assert -t-m+Q(t*(m+1),m+1)==-m
            assert 1-t+Q(m*t,m+1)-1+Q(t,m+1)==0
            fixed+=1
    print('coefficient identities',coeff,'triangle slack',slack,'fixed rows',fixed)

if __name__=='__main__':
    assert __debug__
    check()
