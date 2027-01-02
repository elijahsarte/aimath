"""OpenAI Codex. Laurent inversion and small annulus constants."""
from fractions import Fraction as Q

def check():
    a=Q(1,100000)
    def tail(x):
        return x*(1+4*x+x*x)/(1-x)**4
    assert 4*tail(2*a*a)<Q(1,128)
    assert 4*(tail(2*a)-2*a)<a/2
    assert Q(5+50,1000)/2<Q(1,12)
    assert 128-1>=32 and 14-64<-1
    count=0
    for r in [a,Q(1,2),Q(2,3)]:
        for n in range(1,26):
            for h,l in [(0,1),(1,0),(2,-3)]:
                b=r**n
                x=(h-b*l)/(1-b*b)
                y=(h*b*b-b*l)/(1-b*b)
                assert x-y==h and x*b-y/b==l
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print('Laurent tests',check())
