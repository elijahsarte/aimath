"""OpenAI Codex. Exact controls for the fractional power convolution."""
from fractions import Fraction as Q
from math import comb

from mobius_complex_quartic import add, mul, norm_square, powers, scale

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def series(m, a, b, order):
    cs = [ONE, scale(add(a, b), m)]
    for k in range(2, order+1):
        linear = add(scale(add(a, b), m-k+1), scale(b, 2*(k-1)))
        quad = scale(mul(a, b), k-2)
        cs.append(scale(add(mul(linear, cs[-1]), mul(quad, cs[-2])), Q(1,k)))
    return cs


def controls(p, d, h, b, u, zeta):
    assert 0 < h <= 1 and 0 <= d < 2*p and norm_square(zeta) == 1
    m = d+h
    a = add(scale(zeta,u), (-b, Q(0)))
    assert norm_square(a) <= 1 and 0 <= b <= 1 and u > 0
    pole = max(b, u/2)
    shifted = ((u-pole, Q(0)), (pole, Q(0)))
    n = p+4
    original = series(m, a, (b,Q(0)), n)
    integer = series(d, a, (b,Q(0)), n)
    fractional = series(h, a, (b,Q(0)), n)
    major = series(m, *shifted, n)
    z = [v[0] for v in series(d, *shifted, n)]
    unit = (zeta[0], -zeta[1])
    move = add((pole, Q(0)), scale(unit, -b))
    if pole > b:
        assert norm_square(move) <= 1
    unit_powers = powers(unit,n)
    move_powers = powers(move,n)
    for k in range(1,n+1):
        convolution = transfer = ZERO
        for j in range(k+1):
            convolution = add(convolution, mul(integer[j],fractional[k-j]))
            if j:
                phase = mul(unit_powers[j], move_powers[k-j])
                transfer = add(transfer, scale(mul(original[j],phase), comb(k-1,j-1)))
        assert original[k] == convolution
        assert major[k] == transfer and major[k][0] >= z[k] >= 0
        assert norm_square(fractional[k]) <= (h*u)**2
        assert norm_square(integer[k]) <= z[k]**2
        if k > p:
            assert z[k]*(k-p) <= z[k-1]*(k+p-2)
            assert z[k]*(2*p-1) <= 5*z[p]*comb(k+p-2,2*p-2)
            assert norm_square(original[k]) <= (z[k]+h*u*sum(z[:k]))**2
    return n


def run():
    total = 0
    for p in (17, 19):
        for d in (0,1,p-1,p,2*p-1):
            for h in (Q(1,7), Q(2,3), Q(1)):
                for b, u, zeta in (
                        (0, 1, (0, 1)),
                        (Q(1,4), 1, (Q(3,5),Q(4,5))),
                        (Q(7,8), Q(1,8), (-1,0)),
                        (Q(3,4), Q(1,2), (0,1)),
                        (1,2,(1,0))):
                    total += controls(p,d,h,Q(b),Q(u),zeta)
    print("exact coefficient controls", total, flush=True)
    checked = 0
    for p in range(17,101):
        assert Q(10,2*p-1) + Q(11,2*p) < 1
        for s in range(1,p):
            k = p-s
            weight = Q(comb(2*p,s)*k*(2*p+1),p*((p+1)**2-k*k))
            assert comb(p-2,k-1)*2**(s-1) <= 2*weight
            assert sum(comb(j-1,k-1)*2**(j-k) for j in range(k,p)) <= 4*weight
            checked += 1
    print("exact lower-weight controls", checked, flush=True)


if __name__ == '__main__':
    run()
