"""OpenAI Codex. Exact auxiliary Blaschke, coefficient and Stirling checks."""
from fractions import Fraction as Q
from math import comb

def check():
    assert Q(22,7)**3/4*Q(8,7)**2<16
    assert 16*(Q(2,100)+Q(2,128))<1
    assert 2*Q(127,128)*Q(128,129)>1
    n=k=0
    for p in range(2,40):
        for m in range(1,129):
            v=Q(m,2*p+m)
            lam=Q(2*(p-1)*m*(2*p+m),(m+1)*(2*p+m-1))
            assert lam==Q(2*(p-1)*m,m+1)*(2*p+m)/(2*p+m-1)
            assert comb(2*p+m-1,m)==(1-v)*comb(2*p+m,m)
            assert 1/v==1+Q(2*p,m)
            n+=1
    for rnum in range(11):
        for vnum in range(1,10):
            for y in range(-10,11):
                v,r,t=Q(vnum,10),Q(rnum,10),Q(y,10)
                lhs=(v*v+r*r-2*r*v*t)/(1+r*r*v*v-2*r*v*t)
                assert lhs<=((v+r)/(1+v*r))**2
                k+=1
    print('coefficient tests',n,'Blaschke norms',k)

if __name__=='__main__':
    assert __debug__
    check()
