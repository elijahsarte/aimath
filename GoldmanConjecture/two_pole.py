"""Exact polynomial minors for P(z/((1-az)(1-bz)))."""
from functools import cache
from itertools import permutations
from math import comb, factorial


def bound(p, k, n):
    top = 2*k*factorial(n+p)
    bottom = factorial(p+k)*factorial(p-k)*factorial(n-p-1)*(n*n-k*k)
    q, r = divmod(top, bottom)
    assert not r
    return q


@cache
def entry(n, j):
    # Coefficients indexed by exponent of a, total degree n-j.
    return tuple(comb(i+j-1, i)*comb(n-i-1, j-1) for i in range(n-j+1))


def multiply(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def minor(p, k, n):
    rows = (*range(k+1, p+1), n)
    answer = [0]*(n-k+1)
    for cols in permutations(range(k, p+1)):
        term = [1]
        for r, j in zip(rows, cols):
            if j > r:
                break
            term = multiply(term, entry(r, j))
        else:
            inversions = sum(x > y for i, y in enumerate(cols) for x in cols[:i])
            for i, v in enumerate(term):
                answer[i] += (-1)**inversions*v
    return answer


def inverse_row(p, k, n):
    # Independent Lagrange inversion for the low jet z^k.
    result = [0]*(n-k+1)
    for j in range(k, p+1):
        row = [k*comb(j, i)*comb(j, j-k-i) for i in range(j-k+1)]
        assert all(x % j == 0 for x in row)
        for i, v in enumerate(multiply([x//j for x in row], entry(n, j))):
            result[i] += (-1)**(p-j)*v
    return result


if __name__ == "__main__":
    checked = 0
    for p in range(1, 17):
        for k in range(1, p+1):
            for n in range(p+1, p+12):
                coeff = inverse_row(p, k, n)
                assert min(coeff) >= 0 and coeff == coeff[::-1]
                assert sum(coeff) == bound(p, k, n)
                if p-k <= 5:
                    assert coeff == minor(p, k, n)
                checked += 1
    print(checked, "two-pole composition rows")
