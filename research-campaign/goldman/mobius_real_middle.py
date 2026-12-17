"""OpenAI Codex. Exact constants and recurrence checks for real Möbius powers."""
from fractions import Fraction as Q
from math import comb
from mobius_real_exponents import series, norm_square, add, scale


def weight(p,k):
    return Q(comb(2*p,p-k)*k*(2*p+1),p*((p+1)**2-k*k))


def envelope(p,R,C):
    return max((sum(comb(j-1,k-1)*R**(j-k) for j in range(k,p))
                + C*comb(p-1,k-1)*R**(p-k))/weight(p,k) for k in range(1,p+1))


PHASE = [(Q(0),Q(5,4),Q(29,7)),(Q(5,4),Q(3,2),Q(13,4)),
         (Q(3,2),Q(7,4),Q(3)),(Q(7,4),Q(2),Q(13,5))]


def length_check():
    # Convex maximum of pi*|1-b^2+bu*zeta|-u+2b at u=0 or |A|=1.
    total = 0
    for R,_,L in PHASE[1:]:
        for i in range(int(64*R),128):
            lo,b = Q(i,128),Q(i+1,128)
            D = 1-lo**2
            assert Q(22,7)*D+2*b < L
            y = b-R**2/(2*b)
            t = (L-2*b)*Q(7,15)-y
            assert t>0 and t*t>y*y+D
            total += 1
    return total


def verify(p):
    # First step, normalized by S.
    assert (6*p + (p-1)/weight(p,p-1))/(p+1) <= 2*p
    W = weight(p,1)
    D = p*(2*p+1)
    # d < p.
    c = max(Q(comb(p+2,d),comb(p-1,d-1)) for d in range(1,p))
    assert 1/W+2*envelope(p,Q(2),c) < D
    # Signed numerator. Compare squares using pi > 157/50.
    P = p*(2*p-1)
    a = 2*(2*p-1)*(p-1)-1
    b = 16*p*Q(50,157)
    c = 4*(P-1)-(8*p*Q(50,157))**2
    assert a>0 and 4*a*c>b*b
    assert 4*p+1+2*p+Q(1,p) < 2*p*(p+1)
    for _,R,L in PHASE:
        gain = 1+L*p/(p+1)*(1+(L*p+2)/(p+2))
        assert 1/W+2*envelope(p,R,gain)<D
    # Positive numerator, Jensen. First two scaled steps are below 17p/4 and 35p/8.
    assert (Q(17,4)-2)**2 >= 5
    assert (Q(35,8)-2)**2 >= 4+(1+Q(1,p))**2
    K = (p-1)*(2*p-1)
    extra = 1/(1-Q(p,K))
    den = 1/(1-Q(1,comb(2*p-1,p)))
    gain = max(1,Q(17*p,4*(p+1)),Q(17*p*35*p,32*(p+1)*(p+2)))
    assert 1/W + 2*envelope(p,Q(1),Q(1))*extra*den*gain < D


def check_series(p,d,h,b,u,zeta):
    m = d+h
    a = add(scale(zeta,u),(-b,0))
    assert 0 < u and 0 <= b <= 1 and norm_square(zeta)==1 and norm_square(a)<=1
    if m>2*p:
        assert m<=6*p and 4*u*u<=norm_square(add((1-b*b,0),scale(zeta,b*u)))
    v = max(b,u/2)
    limit = 2*p+6
    C = series(m,a,(b,0),limit)
    z = [x[0] for x in series(d,(u-v,0),(v,0),limit)]
    Qn = [x[0] for x in series(h,(0,0),(v,0),limit)]
    H = [sum(z[i]*Qn[j-i] for i in range(1,j+1)) for j in range(limit+1)]
    cases = 0
    for j in range(1,limit):
        cases += 1
        assert (j+1)*H[j+1] == ((d*u+h*v+(2*v-u)*j)*H[j]
                  +v*(u-v)*(j-1+h)*H[j-1]+d*u*Qn[j])
        assert j*d*u*Qn[j] <= h*v*H[j]
        assert norm_square(C[j]) <= (h*u+2*max(H[:j+1]))**2
        if d>=p and j>=p:
            if u<v:
                assert (j+1-p)*H[j+1] <= (j+p)*H[j]
            else:
                m1 = H[j]+Qn[j]
                x = (j+1)*(H[j+1]+Qn[j+1])/m1
                assert (x-2*p)**2 <= 4*p*p+j*j
    return cases


if __name__ == '__main__':
    print('phase intervals',length_check())
    total = 0
    for p in range(4,17):
        verify(p)
        for d in (1,p-1,p,2*p-1,2*p,5*p):
            for h in (Q(1,3),Q(4,5)):
                for b,u,zeta in ((0,Q(1,4),(0,1)),(Q(1,4),Q(1,3),(Q(3,5),Q(4,5))),
                                 (Q(1,2),Q(1,5),(-1,0)),(Q(99,100),Q(1,1000),(0,1))):
                    total += check_series(p,d,h,Q(b),u,zeta)
    print('valences 4..16 passed, coefficient checks',total)
