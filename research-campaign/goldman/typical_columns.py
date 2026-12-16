"""Only first-row products are needed for the typical lift test."""
from fractions import Fraction as Q
from math import comb
from lifting import D

def check():
    count=0
    for p in range(3,160):
        # d[l] at n=p for parameter p-1, extended by d[p]=1.
        d=[comb(2*p,p-t)*t//p for t in range(p+1)]
        assert d[p]==1
        for k in range(2,max(11*p//20,p//2+1)+1):
            t=p-k
            A,B=d[t:t+2]
            assert 4*sum((i-1)*d[t+i-1] for i in range(3,k+2))<=4*B+A
            count+=1
    r=Q(11,29)
    assert (1-r)**-2-1+2*r/(73*(1-r)**3)<1+Q(72,73)/(4*r)
    return count

def rows():
    checks=0
    for p in range(3,21):
        for k in range(2,max(11*p//20,p//2+1)+1):
            for a in range(1,45):
                c=[D(p-1,k-i,a) for i in range(0,k+1)]
                A,B=c[1:3]
                assert B<=2*A
                assert 4*(a+k-1+sum((i-1)*c[i] for i in range(3,k+1)))<=4*B+A
                assert (B+Q(A,4))**2>=B**2+Q(1,a+k-1)+sum(
                    Q(c[i]**2,i-1) for i in range(3,k+1))
                checks+=1
    return checks

if __name__=='__main__':
    print(check(),'first-row tests',rows(),'offset tests')
