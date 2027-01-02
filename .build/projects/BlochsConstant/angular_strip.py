"""Rational constants for the small-third-moment angular projection strip."""
from fractions import Fraction as Q

R, s = Q(59, 100), Q(21, 25)
floor = Q(897141, 2000000)
goal = Q(22428203, 50000000)
cut = Q(9, 20)
q = (R/s)**4
energy = (1-s*s)**-2-1
odd = R**6/s**4*(Q(1, 9)+q/25+q*q/(49*(1-q)))
even = R**8/(16*s**6)*(1+q)/(1-q)**3


def cosine(t):
    return (1-t*t)/(1+t*t)


def third(t, v):
    c = cosine(t)
    return 4*c*(cosine(t*v)-c)


def check():
    residual = energy-(R-cut)**2/odd
    assert 0 < residual*even < Q(255, 1000)**2
    assert Q(255, 1000)/40000 < floor-goal
    assert energy*even < (40000*(cut-goal))**2
    # Rational half-angle coordinates. Test the closed expression against
    # the actual cubed directions via real and imaginary parts.
    for j in range(31):
        t = Q(j, 50)
        for k in range(-20, 21):
            v = Q(k, 20)
            w = cosine(t)/(cosine(t)+cosine(t*v))
            diff = w*v*(1+t*t)/(1+t*t*v*v)
            weights = ((1-w+diff)/2, (1-w-diff)/2, w)
            assert min(weights) >= 0
            xs = (cosine(t), cosine(t), -cosine(t*v))
            ys = tuple(2*u/(1+u*u) for u in (t, -t, -t*v))
            def avg(z):
                return sum(a*b for a, b in zip(weights, z))
            assert avg(xs) == avg(ys) == 0
            real = avg(4*x**3-3*x for x in xs)
            imag = avg(3*y-4*y**3 for y in ys)
            assert real**2+imag**2 == third(t, v)**2
            assert 0 <= third(t, v) <= 8*t*t*(1-v*v)
    print("1271 balanced triples and exact energy inequalities passed")


if __name__ == "__main__":
    check()
