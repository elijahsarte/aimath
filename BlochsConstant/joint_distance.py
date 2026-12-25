"""Rational Bernstein certificates for the shifted eastern grid."""
from fractions import Fraction as Q

# Nominal microradians and mu numerators from inverse_contact_shifted.DATA.
GRID = [(76962, 423779577360), (80956, 423391108000),
        (84949, 444012757850), (88941, 443924257690),
        (92933, 456447275140), (96924, 439165358000),
        (100914, 438222439920), (104904, 433309570740)]


def error(i):
    r = Q(77 + 4*i, 2000)
    low = 2*(r - r**3/3 + r**5/5 - r**7/7)
    high = low + 2*r**9/9
    t = Q(GRID[i][0], 10**6)
    return max(abs(low-t), abs(high-t))


def split(p):
    a, b, c, d = p
    mid = (a+3*b+3*c+d)/8
    return ((a, (a+b)/2, (a+2*b+c)/4, mid),
            (mid, (b+2*c+d)/4, (c+d)/2, d))


def evaluate(p, t):
    a, b, c, d = p
    s = 1-t
    return a*s**3 + 3*b*s*s*t + 3*c*s*t*t + d*t**3


def enclose(p, tol):
    if tol <= 0:
        raise ValueError("positive tolerance required")
    best = max(p[0], p[3])
    pending = [p]
    leaves = 0
    while pending:
        q = pending.pop()
        best = max(best, q[0], q[3])
        if max(q) <= best + tol:
            leaves += 1
            continue
        pending.extend(split(q))
    return best, best + tol, leaves


def restricted(p, low, high, left_price=0, right_price=0):
    """Add an affine price and reparameterize [low, high] onto [0, 1]."""
    low, high = Q(low), Q(high)
    if not 0 <= low <= high <= 1:
        raise ValueError("extrapolation")
    row = tuple(v + Q((3-i)*left_price + i*right_price, 3)
                for i, v in enumerate(p))

    def blend(params):
        values = row
        for t in params:
            values = tuple((1-t)*a + t*b for a, b in zip(values, values[1:]))
        return values[0]

    return tuple(blend([low]*(3-i) + [high]*i) for i in range(4))


def segment(i):
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    e, f = error(i), error(i+1)
    # Divide out the old full-segment maximum, including its angle error.
    scale = max(m, n)*(h+max(e, f))**2
    m, n = m/scale, n/scale
    p = (m*e**2, (2*m*e*(h+e)+n*(h+f)**2)/3,
         (m*(h+e)**2+2*n*f*(h+f))/3, n*f**2)
    for j in range(9):
        t = Q(j, 8)
        assert evaluate(p, t) == (1-t)*m*(h*t+e)**2 + t*n*(h*(1-t)+f)**2
        left, right = split(p)
        assert evaluate(left, t) == evaluate(p, t/2)
        assert evaluate(right, t) == evaluate(p, (1+t)/2)
    for low, high in [(0, 1), (Q(1, 5), Q(2, 3)), (Q(1, 2), Q(1, 2))]:
        q = restricted(p, low, high, -2, 3)
        for j in range(5):
            u = Q(j, 4)
            t = low + (high-low)*u
            assert evaluate(q, u) == evaluate(p, t) - 2 + 5*t
    return enclose(p, Q(1, 10**10))


if __name__ == "__main__":
    print("left_urad floor_lower ceil_upper leaves (scale 10^10)")
    for i in range(len(GRID)-1):
        lo, hi, leaves = segment(i)
        assert 0 < lo <= hi < Q(1, 4)
        print(GRID[i][0], int(lo*10**10), -int(-hi*10**10 // 1), leaves)
