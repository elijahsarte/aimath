"""OpenAI Codex. Rational tests for Goodman rows and closed-disk valence."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import isqrt
from polynomial_grid import certificate


def weight(p, j, n):
    value = Q(n,j)
    for i in range(1,p+1):
        if i != j:
            value *= Q(n*n-i*i, abs(j*j-i*i))
    return value


def modulus_floor(value, scale):
    a,b = map(Q,value)
    s = (a*a+b*b)*scale**2
    return isqrt(s.numerator//s.denominator)


def violation(coeffs, p, n, scale):
    """Return True only for a certified strict violation of the nth row."""
    if not (1 <= p < n < len(coeffs) and scale >= 1 and coeffs[0] == (0,0)):
        raise ValueError("invalid Goodman inputs")
    lhs = modulus_floor(coeffs[n], scale)
    rhs = sum(weight(p,j,n)*(1+modulus_floor(coeffs[j],scale))
              for j in range(1,p+1))
    return lhs > rhs


def shell(height, p):
    """Finite step of a fair counterexample search as height increases."""
    if not 1 <= p < height:
        raise ValueError("height must exceed valence")
    vals = sorted({Q(i,j) for i in range(-height,height+1) for j in range(1,height+1)})
    gaussians = tuple(product(vals, repeat=2))
    scale = 2**height
    for degree in range(p+1,height+1):
        for tail in product(gaussians, repeat=degree):
            if tail[-1] == (0,0):
                continue
            coeffs = ((0,0),)+tail
            for n in range(p+1,degree+1):
                if not violation(coeffs,p,n,scale):
                    continue
                passed,_ = certificate(coeffs,p,scale)
                if passed:
                    yield coeffs,n
                break


def explicit_mesh(coeffs, p, scale):
    """Independent direct enumeration on small meshes for regression."""
    def powers(z,n):
        result = [(1,0)]
        for _ in range(n):
            x,y = result[-1]
            a,b = z
            result.append((x*a-y*b,x*b+y*a))
        return result

    from math import comb
    from polynomial_grid import add, mul
    d = len(coeffs)-1
    nodes = [(Q(x,scale),Q(y,scale)) for x in range(-scale,scale+1)
             for y in range(-scale,scale+1) if x*x+y*y<=scale*scale]
    ps = {z:powers(z,d) for z in nodes}
    exps = [list(product(range(d+1),repeat=k+1)) for k in range(p+1)]
    for grid in combinations_with_replacement(nodes,p+1):
        for k in range(1,p+1):
            out = (0,0)
            for exp in exps[k]:
                t = sum(exp)+k
                if t>d:
                    continue
                v = coeffs[t]
                for z,i in zip(grid,exp):
                    v = mul(v,ps[z][i])
                out = add(out,v)
            cap = Q(2,scale)*sum((abs(a)+abs(b))*(i-k)*comb(i,k)
                                  for i,(a,b) in enumerate(coeffs) if i>=k)
            if max(map(abs,out)) > cap:
                break
        else:
            return False
    return True


if __name__ == '__main__':
    checks = 0
    for p,d in [(1,2),(1,3),(2,3),(2,4)]:
        for v in product((Q(0),Q(1),-Q(1,3)),repeat=d):
            if not v[-1]:
                continue
            coeffs = [(0,0)]+[(a,a/2) for a in v]
            passed,_ = certificate(coeffs,p,1)
            assert passed == explicit_mesh(coeffs,p,1)
            checks += 1
    assert violation([(0,0),(0,0),(0,1)],1,2,10)
    assert not violation([(0,0),(1,0),(2,0)],1,2,10)
    assert not violation([(0,0),(1,0),(3,0)],1,2,1)
    print(checks)
