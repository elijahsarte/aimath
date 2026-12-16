"""OpenAI Codex. Exact disk root counts by crossings of a rational parameter."""
from fractions import Fraction as Q
from cayley_valence import eval_poly, remainder, sturm, trim, variation
from polynomial_grid import add, mul


def convolution(a, b):
    out = [(0,0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] = add(out[i+j],mul(x,y))
    return out


def numerator(coeffs):
    d = len(coeffs)-1
    plus, minus = [[(1,0)]], [[(1,0)]]
    for _ in range(d):
        plus.append(convolution(plus[-1],[(1,0),(0,1)]))
        minus.append(convolution(minus[-1],[(1,0),(0,-1)]))
    out = [(0,0)]*(d+1)
    for k,a in enumerate(coeffs):
        out = [add(x,mul(a,y)) for x,y in zip(out,convolution(plus[k],minus[d-k]))]
    return out


def root_count(coeffs, target=(0,0)):
    vals = [tuple(map(Q,z)) for z in coeffs]
    while vals and not any(vals[-1]):
        vals.pop()
    if len(vals)<2:
        raise ValueError("nonconstant polynomial required")
    vals[0] = add(vals[0],(-target[0],-target[1]))
    n = numerator(vals)
    d = len(n)-1
    if not any(n[-1]):
        raise ValueError("target reached on the unit circle")
    if not n[-1][1]:
        n = [(-b,a) for a,b in n]
    real = trim([a for a,_ in n])
    imag = [b for _,b in n]
    limit = Q(2)+max(abs(a/f[-1]) for f in (imag,real) if f for a in f)
    imag_seq = sturm(imag)
    real_seq = sturm(real) if real else []
    a,b = imag,real
    while b:
        a,b = b,remainder(a,b)
    both = sturm(a)
    if variation(both,-limit) != variation(both,limit):
        raise ValueError("target reached on the unit circle")

    def crosses(lo,hi,lv,hv):
        if lv == hv:
            return 0
        if lv-hv == 1 and variation(real_seq,lo)==variation(real_seq,hi):
            if eval_poly(real,lo) <= 0:
                return 0
            return int(eval_poly(imag,hi)>0)-int(eval_poly(imag,lo)>0)
        mid = (lo+hi)/2
        while not eval_poly(imag,mid) or (real and not eval_poly(real,mid)):
            mid = (lo+mid)/2
        mv = variation(imag_seq,mid)
        return crosses(lo,mid,lv,mv)+crosses(mid,hi,mv,hv)

    total = crosses(-limit,limit,variation(imag_seq,-limit),variation(imag_seq,limit))
    end_change = 0 if d%2==0 else -1 if imag[-1]>0 else 1
    return total+(d+end_change)//2


if __name__ == '__main__':
    from itertools import combinations_with_replacement
    candidates = [(0,0),(Q(3,5),Q(1,2)),(0,2),
                  (-Q(4,3),Q(1,5)),(Q(3,5),-Q(4,5))]
    inside = boundary = 0
    for d in range(1,7):
        for roots in combinations_with_replacement(candidates,d):
            vals = [(1,0)]
            for a,b in roots:
                vals = convolution(vals,[(-a,-b),(1,0)])
            count = sum(a*a+b*b<1 for a,b in roots)
            if any(a*a+b*b==1 for a,b in roots):
                try:
                    root_count(vals)
                except ValueError:
                    boundary += 1
                else:
                    raise AssertionError(roots)
            else:
                assert root_count(vals)==count, roots
                inside += 1
    assert root_count([(0,0),(1,0),(0,0),(-Q(17,50),0)], (Q(13201,20000),0))==2
    for radius, expected in [(Q(1),1),(Q(17,10),1),(Q(7,4),3)]:
        coeffs = [(0,0),(radius,0),(0,0),(-Q(17,50)*radius**3,0)]
        assert root_count(coeffs)==expected
    print(inside,boundary)
