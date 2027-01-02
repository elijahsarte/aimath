"""OpenAI Codex. Exact controls for real exponents above twice the valence."""
from fractions import Fraction as Q
from math import comb
from mobius_real_exponents import series, add, scale, norm_square


def constants():
    # pi > 25/8, p >= 17, giving sqrt(2-1/p)-4/pi > 1/p.
    assert (Q(32,25)+Q(1,17))**2 < 2-Q(1,17)
    # Product correction <= (1-E)^(-1), E <= 1/12.
    assert 24*17 <= 16*33
    assert 24*Q(12,11) < 34
    assert 2**17 >= 3*17*18*19 and 2*17 > 17+3
    assert 81*Q(3,4)**17 < 1 and Q(1,34)+Q(24,11) < 3


def scalar(p,n):
    t = n+1-p
    r = p*(2*p-1)
    L = Q((n+1)*(n+p), t)
    assert L == n+2*p+Q(r,t)
    assert L**2-4*p*L-n*n == -2*p+Q(2*(p-1)*r,t)+Q(r*r,t*t)
    X = L if t <= (p-1)*(2*p-1) else L+Q(2*p,t)
    assert X*X-4*p*X-n*n >= 0
    assert X <= L*(1+Q(2*p,t*t))


def coeffs(p,d,h,b,u,zeta):
    m = d+h
    assert m > 2*p and 0 < h < 1
    a = add(scale(zeta,u),(-b,Q(0)))
    assert norm_square(zeta) == 1 and norm_square(a) <= 1
    # All samples have m<=6p, so sin(pi p/m)>=1/2.
    center = add((1-b*b,0),scale(zeta,b*u))
    assert m <= 6*p and 4*u*u <= norm_square(center)
    v = max(b,u/2)
    assert 2*u <= 1-v*v+v*u
    limit = 2*p+6
    original = series(m,a,(b,0),limit)
    z = [x[0] for x in series(d,(u-v,0),(v,0),limit)]
    assert z[p+1] <= 6*z[p]
    counts = 0
    for loss in (0,1):
        r = d-loss
        alpha = m-r
        pos = series(r,(u-v,0),(v,0),limit)
        denom = series(alpha,(0,0),(v,0),limit)
        g = [sum(pos[j][0]*denom[i-j][0] for j in range(i+1))
             for i in range(limit+1)]
        for i in range(1,limit):
            counts += 1
            assert g[i+1]*(i+1) == ((r*u+alpha*v+(2*v-u)*i)*g[i]
                                     +v*(u-v)*(i-1+alpha)*g[i-1])
            if u >= v:
                x = (i+1)*g[i+1]/g[i]
                assert x*x <= ((m+i)*v+(r-i)*(u-v))*x + (u-v)*v*i*(i+alpha)
            if i>=p:
                assert g[i+1]*(i+1-p) <= (i+p)*g[i]
            if not loss:
                assert norm_square(original[i]) <= (2*max(g[:i+1]))**2
            elif m*u < 1:
                assert g[i] <= 81*Q(3,2)**i
                assert norm_square(original[i]) <= (h*u+2*d*u*max(g[:i]))**2
    return counts


if __name__ == '__main__':
    constants()
    scalar_count = 0
    for p in range(17,501):
        k = (p-1)*(2*p-1)
        for t in (1,p,k-1,k,k+1,10*k,10**8):
            scalar(p,t+p-1)
            scalar_count += 1
    count = 0
    for p in (17,19,23):
        for d in (2*p,3*p,6*p-1):
            for h in (Q(1,20), Q(4,5)):
                for b,u,zeta in (
                    (0,Q(1,3),(0,1)), (Q(1,8), Q(1,4),(Q(3,5),Q(4,5))),
                    (Q(1,5),Q(1,4),(0,1)), (Q(1,2),Q(1,6),(-1,0)),
                    (Q(99,100),Q(1,200),(0,-1)), (Q(1,2),Q(1,500),(1,0)),
                    (0,Q(1,500),(0,-1))):
                    count += coeffs(p,d,h,Q(b),u,zeta)
    print('scalar checks',scalar_count,'coefficient checks',count)
