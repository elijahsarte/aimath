"""OpenAI Codex. Coefficient identities and arithmetic for the cluster calibration."""
from math import comb, factorial
from fractions import Fraction as Q

def coefficients():
    count=0
    for p in range(2,41):
        for j in range(p+1):
            d=comb(2*p+1,j+1)-comb(2*p+1,j)
            assert d*factorial(2*p-j)*factorial(j)*(j+1)*(2*p+1-j)==2*(p-j)*factorial(2*p+1)
            assert d>=int(j<p)
            count+=1
        # The triangular Fourier solve on every column.
        for k in range(p):
            a=[int(j-1==k)+int(j==k) for j in range(1,p+1)]
            w=[Q(0)]*(p+1)
            for j in range(p,0,-1):
                w[j-1]=(a[j-1]+(j-1)*w[j])/j
                assert j*w[j-1]-(j-1)*w[j]==a[j-1] and 0<=w[j-1]<=1
            if k==0:
                assert w[0]==1 and not any(w[1:])
    print('coefficient tests',count)

def budget():
    R=100
    g=Q(1,R**30)
    assert 3*2<=R and (1+Q(1,R**40))**2<2
    assert Q(1001,1000)/3<1
    assert Q(1001,1000)/99<Q(11,100)**2
    assert Q(89,100)*(1-Q(1,R**39))>Q(4,5)
    assert 2*(1-Q(1,R**39))>1
    assert Q(4,5)**2>Q(1,2)
    assert 2*24**2*4<R**3
    assert (1+2*g)*Q(9,10)**2<1-g and (1-2*g)*Q(11,10)**2>1+g
    assert (1+g)/(1-2*g)<Q(11,10)
    assert (1-g)/Q(11,10)-16*g>Q(4,5)
    assert 2*(1+2*g)*Q(11,10)<4
    assert Q(3,2)*(8*Q(3,2)+4)+4<30
    assert 4*R**3*2+2*R**2+4*R**2<R**4
    assert 30+8*R**2+2*R**4<R**5
    assert 1-R**5*g>Q(99,100)
    assert Q(49,100)-Q(1,10)>Q(3,10)
    assert Q(5,2)*R**12<R**13
    assert 2*R**13*R**6<R**20
    assert 2*R**13<R**50
    assert Q(1,4)*R**35>R**34
    assert Q(1,2)*R**33>R**20+R**15
    assert Q(8,10)-Q(1,R**35)>Q(1,2)
    print('scalar budgets passed')

if __name__=='__main__':
    assert __debug__
    budget()
    coefficients()
