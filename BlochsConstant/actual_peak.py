"""Enclose the actual shifted-grid peak at arbitrary decimal precision."""
from fractions import Fraction as Q
from joint_distance import GRID, error, signed


def displacement(i, tol):
    r = Q(77+4*i, 2000)
    s = -Q(GRID[i][0], 10**6)
    term = 2*r
    j = 1
    while abs(term) > tol:
        s += term
        term *= -r*r*j/(j+2)
        j += 2
    return min(s, s+term), max(s, s+term)


def peak(i, digits):
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    tol = Q(1, 10**(digits+6))
    a, b = displacement(i, tol)
    c, d = displacement(i+1, tol)
    assert max(map(abs, (a, b, c, d))) < h/100
    # Outside the middle half use t(1-t) <= 3/16 and expand squares.
    edge = max(m, n)*h*h*(Q(3, 16)+Q(2, 100)+Q(1, 10000))
    def value(t, e, f):
        return m*(1-t)*(h*t-e)**2+n*t*(h*(1-t)+f)**2
    def slope(t):
        x, y = h*t-a, h*(1-t)+d
        return m*x*(2*h*(1-t)-x)+n*y*(y-2*h*t)
    lo, hi = Q(1, 4), Q(3, 4)
    assert value(Q(1, 2), b, c) > edge
    assert slope(lo) > 0 > slope(hi)
    # The derivative is quadratic with opposite endpoint signs.
    while hi-lo > tol:
        t = (lo+hi)/2
        if slope(t) > 0:
            lo = t
        else:
            hi = t
    lower = value(lo, b, c)/scale
    upper = (value(lo, a, d)+10*max(m, n)*h*h*(hi-lo))/scale
    assert 0 <= upper-lower < Q(1, 10**digits)
    return lower, upper


if __name__ == "__main__":
    rows = []
    for i in range(len(GRID)-1):
        l, u, _ = signed(i)
        a, b = peak(i, 84)
        assert l <= a <= b <= u
        k = a*10**80 // 1
        assert b*10**80 < k+1
        rows.append((a, b))
        print(i, k)
    winner = max(range(len(rows)), key=lambda j: rows[j][0])
    assert all(j == winner or rows[j][1] < rows[winner][0] for j in range(len(rows)))
    print("winner", winner)
