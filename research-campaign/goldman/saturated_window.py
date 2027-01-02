"""OpenAI Codex. Rational estimates for a saturated linear window."""
from fractions import Fraction as Q
from math import comb


def area(a):
    if a==1:
        return Q(51,100)
    if a==2:
        return 3*Q(51,100)+3*Q(5,2)
    C=Q(17,8)
    w=max(1-Q(2,a),Q(2,a))
    first=a*C**(2*a-2)
    second=w*a*a*C**(2*a-2)*(Q(83,100)+(a-1)*Q(59,100)/C)**2
    third=a*(a-1)*C**(a-2)*2**a*Q(35,100)
    return Q(2*a-1,2*a)*(first+second+third)


def bounds():
    C=Q(17,8)
    r=Q(99,100)
    assert C*C>=Q(9,2)
    assert Q(2,3)+(1-r)/(1+r)<Q(83,100)**2
    assert Q(1,3)+(1-r)/(1+r)<Q(59,100)**2<Q(35,100)
    assert 1/(1+r)<Q(51,100)
    assert (Q(23,2)-1-r*r)/(4*r*r)<Q(5,2)
    u=Q(1,40)
    m=Q(19,20)
    v=u/m
    z=v/(1-v)**2
    # Ratios for consecutive a>=8: each polynomial factor scales
    # by at most 9/8 except a/(a-1), which is at most 8/7.
    assert z*C*C*Q(8,7)**5<Q(1,4)
    tail=Q(4,3)*area(8)*z**8
    err=Q(2,3)*((1+v)*(sum(area(a)*z**a for a in range(1,8))+tail)/v-area(1))
    assert err<Q(21,50)
    d=Q(29,50)
    assert d*d>Q(1,3)
    assert (1-r)/(1+r)>(d*((1-u)**-2-1))**2
    b=d*((1-v)**-2-1)
    assert b<Q(1,30) and r-b>m
    phase=d*(b/m)*2*v/(1-v)**3
    assert err+phase<Q(43,100)
    assert r+Q(43,100)*(1-r*r)<1
    assert Q(86,100)+b*b+Q(43,100)**2*(1-r*r)<1
    return err,phase


def inverse(n):
    for k in range(1,n+1):
        for j in range(k,n+1):
            # [u^n](1-u) (u/(1+u)^2)^j
            t=n-j
            coeff=(-1)**t*(comb(2*j+t-1,t)+(comb(2*j+t-2,t-1) if t else 0))
            if j==k:
                total=0
            total+=coeff*comb(2*j-1,j-k)
        assert total==int(n==k)


def derivative(a,l):
    direct=sum((-1)**l*2*(a-2*j)*comb(a,j)*comb(a-1,j-l) for j in range(l,a+1))
    assert direct*(2*a-1)==2*a*(-1)**(l-1)*(2*l-1)*comb(2*a-1,a-l)


def ratio(p,j,l):
    b=lambda i:comb(2*p+i-1,i)
    val=Q((2*p*l+j-l)*b(j-l),j*b(j))
    assert val<=l*Q(1,40)**(l-1)


if __name__=='__main__':
    assert __debug__
    print('real and phase bounds:',*(float(t) for t in bounds()))
    for a in range(1,61):
        inverse(a)
        for l in range(1,a+1):
            derivative(a,l)
    count=0
    for p in range(2,301):
        for j in range(1,2+(2*p-1)//39):
            for l in range(2,j+1):
                ratio(p,j,l)
                count+=1
    print('1830 inverse and derivative tests,',count,'ratios passed')
