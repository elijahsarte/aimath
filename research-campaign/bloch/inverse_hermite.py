"""OpenAI Codex. Even-node Hermite interpolation for the antipodal edge."""
from functools import lru_cache
from quadratic_bridge import I, Q, P0, P1, P2, R, phase, third_projection_cap, upper_sqrt


@lru_cache(None)
def fourth_projection_cap():
    n = 60
    bounds = []
    for i in range(83,96,2):
        rho = Q(i,100)
        x = (R/rho)**2
        ratio = x*Q(n+1,n)**6
        assert 0 < ratio < 1
        moment = sum(Q(k**8,(k+1)**2)*x**k for k in range(2,n))
        moment += n**6*x**n/(1-ratio)
        bounds.append(upper_sqrt(R**2*((1-rho**2)**-2-1)*moment))
    return min(bounds)


def phase4(c,t,x):
    den = 1+c*c*x
    c5 = c*c*c*c*c
    return (*phase(c,t,x),48*c5*t*(1-c*c*x)/(den*den*den*den))


@lru_cache(None)
def fourth_cap(a,bottom,top):
    assert 0<a<=Q('.1') and 0<=bottom<=top<=1
    # For negative t the odd derivatives of weights and even derivatives
    # of phases reverse sign, which preserves each absolute bound below.
    t, v = I(0,a), I(bottom,top)
    x = t*t
    scale = (1-v*v)/4
    out = Q(0)
    third_weight = I(0)
    for sign in (1,-1):
        den = 1+sign*v*x
        p = scale/(den*den)
        q = -2*sign*v*p/den
        r = -3*sign*v*q/den
        s = -4*sign*v*r/den
        w = (I(Q(1,2))-(1-v)*(1-x)/(4*den) if sign==1
             else (1+x)*(1-v)/(4*den))
        w1 = 2*t*p
        w2 = 2*p+4*x*q
        w3 = 12*t*q+8*t*x*r
        w4 = 12*q+48*x*r+16*x*x*s
        third_weight -= w4
        g,h,j,k = (l-r for l,r in zip(phase4(sign,t,x),phase4(v,t,x)))
        out += P0*w4.mag()
        out += P1*(4*w3*g+6*w2*h+4*w1*j+w*k).mag()
        out += P2*(6*w2*g*g+12*w1*g*h+w*(3*h*h+4*g*j)).mag()
        out += third_projection_cap()*(4*w1*g*g*g+6*w*g*g*h).mag()
        out += fourth_projection_cap()*(w*g*g*g*g).mag()
    return out+P0*third_weight.mag()


def hermite_floor(left,right,a,anchor,k,threshold):
    assert 0<=left<=right<=a and a>0 and k>=0
    b = (anchor-threshold)/a**2-k*a**2/24
    tests = [left**2,right**2]
    if k and tests[0] < -12*b/k < tests[1]:
        tests.append(-12*b/k)
    return min(threshold+x*(b+k*x/24) for x in tests)


if __name__=='__main__':
    from quadratic_bridge import third_cap, constants
    assert __debug__
    constants()
    a = Q('.00825')
    for i in range(20):
        v, V = Q(i,20),Q(i+1,20)
        k = fourth_cap(a,v,V)
        assert k>0 and k*2*a/24<third_cap(a,v,V)/6
        print(i, float(k), float(k*a**4/96))
