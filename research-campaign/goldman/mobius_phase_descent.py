"""OpenAI Codex. Exact coefficient descent for the first-row phase bound."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def up(x):
    a = isqrt((x.numerator*10**6)//x.denominator)
    return Q(a+1, 1000)


def descent(p, r, b, length, cosine):
    d = e = Q(0)
    for s in range(1, p):
        k = p-s
        allowance = Q(comb(2*p,s)*k*(2*p+1), p*((p+1)**2-k*k))
        rem = max(0, comb(p-1,s)*r**s + d - allowance)
        if k == 1:
            return rem == 0
        # (m-k+1)u may be negative. If so, use convexity in m.
        y = 2*b*(k-1)
        x = p*length
        bound = max((1+b)*(k-1), x, up(x*x + y*y + 2*x*y*cosine))
        d, e = bound*rem/k + e, b*(k-2)*rem/k


def direct(p, b, length):
    target = Q(comb(2*p,p-1)*(2*p+1), p*((p+1)**2-1))
    return sum(comb(p-1,j)*b**(p-1-j)*(length*p)**j/factorial(j+1)
               for j in range(p)) <= target


def test(p, lo, hi, left, right):
    if 2*right < lo:
        return True
    cosine = 1 - lo**2/(2*right**2)
    length = Q(4)
    if cosine <= 0:
        length = Q(22,7)*up(1-left**2)
        if cosine < 0:
            length = min(length, Q(22,7)*(1-left**2)*max(1, -1/(2*cosine)))
    return descent(p, hi, right, length, cosine) or direct(p, right, length)


def cover(p, lo=Q(0), hi=Q(2), left=Q(0), right=Q(1), depth=0):
    if test(p, lo, hi, left, right):
        return 1, depth
    assert depth < 20, (p, lo, hi, left, right)
    if hi - lo >= right - left:
        mid = (lo+hi)/2
        a, b = cover(p, lo, mid, left, right, depth+1)
        c, d = cover(p, mid, hi, left, right, depth+1)
    else:
        mid = (left+right)/2
        a, b = cover(p, lo, hi, left, mid, depth+1)
        c, d = cover(p, lo, hi, mid, right, depth+1)
    return a+c, max(b,d)


def large_constants():
    assert Q(5,9)*Q(1,5) <= Q(1,8) and 4*Q(6,5)+2 <= 7
    assert 1 + Q(7,8)*10 + Q(10,64) < 10
    assert Q(10,9)**68 > 12*69 and Q(10,9)*69 > 70
    assert Q(22,7)*(1-Q(9,10)**2) < Q(3,5)
    assert 1 - Q(9,5)**2/2 < -Q(1,2)
    # Split exp(3/5) after degree 4 and bound the remaining ratios by 1/10.
    x = Q(3,5)
    assert sum(x**i/factorial(i) for i in range(5)) + x**5/factorial(5)*Q(10,9) < Q(11,6)
    assert Q(12,11)**210 > 210*211*212 and Q(12,11) > Q(213,210)


def run():
    large_constants()
    leaves = depth = 0
    for p in range(17, 78):
        count, level = cover(p)
        leaves += count
        depth = max(depth, level)
        if p % 10 == 0:
            print(p, leaves, depth, flush=True)
    print('17..77', leaves, depth, flush=True)
    for p in range(78, 414):
        assert descent(p, Q(9,5), Q(1), Q(4), Q(1)), p
        if p < 210:
            assert direct(p, Q(1), Q(3,5)), p
    print('78..413 passed', flush=True)


if __name__ == '__main__':
    run()
