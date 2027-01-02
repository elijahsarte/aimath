"""OpenAI Codex. Exact algebra and rational controls for a saturated initial column."""
from fractions import Fraction as Q
from math import comb
from projection_error import times,plus,norm


def radius():
    r=Q(16,25)
    t=sum(r**(2*j+1)/(2*j+1) for j in range(10))+r**21/(21*(1-r*r))
    assert r*t<Q(697,1000)**2 and Q(1697,1000)**2<Q(9,2)*r
    assert 2*Q(9,2)<Q(23,2)
    assert Q(54,5)+Q(24,42)<Q(23,2)
    assert Q(4,3)<Q(25,16)
    assert 6*(2-Q(1,16))>Q(23,2)


def charge(k):
    assert (k-1)*(k+1)<=k*k
    first=Q(24,5)*(Q(9,2)*Q(k*k,k+1)-Q(4,3)*(k==2))
    second=Q(24,k+2)+Q(24,5)*(k==2)
    ratio=(first+second)/(2*k-1)
    if k<4:
        assert ratio==[Q(166,15),Q(267,25)][k-2]
    else:
        assert 2*k*k<=(k+1)*(2*k-1)
    assert ratio<Q(23,2)


def algebra(p):
    L=2*p+2
    assert Q(4*L,L-1)<=Q(24,5)
    assert comb(2*p+1,2)==p*(2*p+1)
    count=0
    for i in range(7):
        b1=Q(i,6)
        x=b1*b1
        for j in range(-4,5):
            for k in range(-2,3):
                b2=(Q(j,8),Q(k,6))
                c2=plus((x,0),times((2,0),b2))
                y=plus((L*x,0),times((-1,0),c2))
                assert norm(y)-(L-1)**2==(L-1)*(1-norm(c2)-L*(1-x*x))+4*L*norm(b2)
                assert times((p,0),y)==plus((comb(2*p+1,2)*x,0),times((-2*p,0),b2))
                d=1-x
                if 3*norm(b2)<=d and 1-norm(c2)+Q(24,5)*norm(b2)<=Q(23,2)*d:
                    assert norm(y)<(L-1)**2 or (d==0 and norm(y)==(L-1)**2)
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    radius()
    for k in range(2,10002):
        charge(k)
    print('10000 charges and',sum(algebra(p) for p in range(2,42)),'column checks passed')
