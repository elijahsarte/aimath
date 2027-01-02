"""Exact winding counts for the normalized critical fiber."""
from fractions import Fraction as Q
from math import gcd
from polynomial_winding import root_count


def divide_x_minus_one(a):
    """Divide an ascending coefficient list exactly by x-1."""
    q = [-a[0]]
    for k in range(1, len(a)-1):
        q.append(q[-1]-a[k])
    assert q[-1] == a[-1]
    return q


def critical_fiber(p, n):
    assert 1 <= p < n
    a = [0]*(n+1)
    a[0] = -(n-p)
    a[p] += n
    a[n] -= p
    a = divide_x_minus_one(divide_x_minus_one(a))
    d = n-p
    formula = [-(j+1)*d if j < p else -p*(n-j-1)
               for j in range(n-1)]
    assert a == formula
    return [(x, 0) for x in a]


def scaled_count(p, n, radius):
    # Roots of F(R z) in |z|<1 are exactly roots of F in |x|<R.
    coeffs = [(a*radius**k, b*radius**k)
              for k, (a, b) in enumerate(critical_fiber(p, n))]
    return (root_count(coeffs) if len(coeffs)>1 else 0) + 2


def check(max_p=4, max_n=12):
    rows = []
    boundary_cases = []
    # Coefficient division is checked over a larger exact parameter grid.
    for p in range(1,31):
        for n in range(p+1,101):
            critical_fiber(p,n)
    for p in range(1, max_p+1):
        for n in range(p+1, max_n+1):
            counts = []
            for j in (4,8,12):
                try:
                    count = scaled_count(p,n,1+Q(1,2**j))
                except ValueError as error:
                    count = str(error)
                    boundary_cases.append((p,n,j,count))
                else:
                    assert count >= p+gcd(p,n), (p,n,j,count)
                counts.append(count)
            row = (p,n,*counts)
            rows.append(row)
            print(row, flush=True)
    print("tested",len(rows),"(p,N) pairs; radii 17/16,257/256,4097/4096",flush=True)
    print("exact radius-boundary cases",boundary_cases,flush=True)
    assert not boundary_cases


if __name__ == "__main__":
    check()
