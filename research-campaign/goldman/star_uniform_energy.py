"""OpenAI Codex. Cauchy–Green, calibrated variations and polynomial majorants."""
from fractions import Fraction as Q
from math import comb, prod


def trace():
    count = 0
    # W=z^j, U=z^a bar(z)^b with normalized measures.
    for j in range(1, 25):
        for a in range(17):
            for b in range(42):
                boundary = j if j+a == b else 0
                disk = Q(j*b, b) if b and j-1+a == b-1 else 0
                assert boundary == disk
                count += 1
    return count


def calibrate(N=40):
    # E_l=z^l+z^(-l) as a polynomial in x.
    E = [[2], [2, -1]]
    for j in range(2, N):
        last = E[-1]
        E.append([2*a-b-c for a,b,c in zip(last+[0], [0]+last, E[-2]+[0,0], strict=True)])
    for j,row in enumerate(E):
        assert sum(abs(a)*20**k for k,a in enumerate(row)) <= 2*24**j

    count = 0
    for j in range(1, N+1):
        w = [Q(0)]*(j+1)
        for i in range(j, 0, -1):
            w[i-1] = (Q(int(i==j), 2)+(i-1)*w[i])/i
        assert max(map(abs, w)) <= 1
        f = [Q(0)]*(j+1)
        f[1] = w[0]
        for i in range(1, j):
            for k,c in enumerate(E[i]):
                f[k+1] += c*w[i]
        for a in range(1, 4):
            size = sum(abs(f[k])*prod(range(k-a+1, k+1))*20**(k-a)
                       for k in range(a, j+1))
            assert 2*size <= 64**j
        # Recover from polynomial coefficients by x^a=(1-z)^a(1-1/z)^a.
        u = [sum(((-1)**k*comb(2*a, a+k)*f[a+1] for a in range(k, j)),Q(0))
             for k in range(j+2)]
        for i in range(1, j+2):
            assert 2*((1-i)*u[i]+i*u[i-1]) == int(i==j)
            count += 1
    return count


if __name__ == '__main__':
    assert __debug__
    print('trace', trace(), 'variation', calibrate())
