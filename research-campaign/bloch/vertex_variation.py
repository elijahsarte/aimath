"""OpenAI Codex. Exact stress flux for the two-sheet model w=z²."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def local_flux(a, b, u, v, n):
    """Integrate the flux against (1-r²)^n times displacement (u,v)."""
    # The inverse log harmonic term is Re((a+ib)*sqrt(w)).
    # After angular integration the two-sheet stress is independent of angle.
    flux = ((a*a-b*b)*u-2*a*b*v)/2
    # Integrate the expanded radial derivative on [0,1].
    value = Q(0)
    for k in range(1, n+1):
        value += 2*k*((-1)**k)*comb(n,k)*flux/Q(2*k)
    return value


def stress_check(a, b, x, y, radius):
    """Compute stress times the unit normal using squared chart derivatives."""
    # (x,y) is w/r. If L=u+iv then (R_x+iR_y)^2=conjugate(L')².
    xx = ((a*a-b*b)*x+2*a*b*y)/(4*radius)
    xy = ((a*a-b*b)*y-2*a*b*x)/(4*radius)
    result = xx*x+xy*y, xy*x-xx*y
    assert result == ((a*a-b*b)/(4*radius), -2*a*b/(4*radius))


def area_check(a, b, c, d):
    determinant = a*d-b*c
    if determinant <= 0:
        return 0
    x, y, cross = a*a+c*c, b*b+d*d, a*b+c*d
    P = x*((x+3*y)**2-12*cross**2)/16
    assert P >= determinant**3
    assert (P == determinant**3) == (x == y and cross == 0)
    assert (x+y)*determinant**2 <= 2*P
    if P <= determinant**2:
        assert determinant <= 1
        if determinant == 1:
            assert x == y == 1 and cross == 0
    return 1


if __name__ == '__main__':
    tested = 0
    for a,b,u,v in product(map(Q, range(-2,3)), repeat=4):
        for n in range(1, 12):
            assert local_flux(a,b,u,v,n) == -((a*a-b*b)*u-2*a*b*v)/2
            tested += 1
    for t in map(Q, range(-20,21)):
        for a,b in product(map(Q, range(-3,4)), repeat=2):
            x,y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            stress_check(a,b,x,y,1/(1+abs(t)))
    affine = sum(area_check(*v) for v in product((Q(i, 3) for i in range(-6, 7)), repeat=4))
    print(tested, 41*49, affine)
