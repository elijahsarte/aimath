"""OpenAI Codex. Exact certificates for finite valence on the closed unit disk."""
from fractions import Fraction
from math import comb, lcm


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def homogeneous_extend(h, node):
    out = [h[0]]
    for prev in h[1:]:
        out.append(add(prev, mul(node, out[-1])))
    return out


def certificate(coeffs, p, scale):
    """Return (verified, checked prefixes). Coefficients are pairs of rationals."""
    if not 1 <= p or not 1 <= scale:
        raise ValueError("positive valence and mesh scale required")
    raw = [tuple(Fraction(component) for component in a) for a in coeffs]
    while raw and not any(raw[-1]):
        raw.pop()
    degree = len(raw)-1
    if degree < 1:
        return False, 0
    if degree <= p:
        return True, 0
    denominator = lcm(*(a.denominator for value in raw for a in value))
    ints = [tuple(int(a*denominator) for a in value) for value in raw]
    scaled = [tuple(a*scale**(degree-i) for a in val) for i, val in enumerate(ints)]
    bounds = [2*scale**(degree-k)*sum(
        (abs(a)+abs(b))*(i-k)*comb(i,k)
        for i,(a,b) in enumerate(ints) if i >= k) for k in range(p+1)]
    nodes = [(x,y) for x in range(-scale,scale+1) for y in range(-scale,scale+1)
             if x*x+y*y <= scale*scale]
    count = 0

    def walk(start, k, h):
        nonlocal count
        for i in range(start,len(nodes)):
            new = homogeneous_extend(h, nodes[i])
            if k:
                count += 1
                re = im = 0
                for j in range(degree-k+1):
                    x,y = mul(scaled[k+j], new[j])
                    re += x
                    im += y
                if scale*max(abs(re),abs(im)) > bounds[k]:
                    continue
                if k == p:
                    return False
            if not walk(i,k+1,new[:-1]):
                return False
        return True

    return walk(0,0,[(1,0)]+[(0,0)]*degree), count


if __name__ == '__main__':
    for p, scale, dense, expected in [
        (1, 1, [0, 1, Fraction(1,10)], True),
        (1, 2, [0, 0, 1], False),
        (2, 2, [0, 0, 1, Fraction(1,10)], True),
        (2, 12, [0, 1, 0, Fraction(-17,50)], True),
        (2, 3, [0, 0, 0, 1], False),
    ]:
        passed, checked = certificate([(a,0) for a in dense], p, scale)
        print(p, scale, passed, checked)
        assert passed == expected
