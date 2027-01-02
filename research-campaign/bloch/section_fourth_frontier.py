"""Exact fourth-order q-bridge trial on the section-1 near-v=1 cells."""
from functools import lru_cache
from math import factorial

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import Q, R, point_lower52, records, reprice
from moving import envelope
from quadratic_bridge import third_projection_cap
from radius_cover47 import I, P0, P1, P2, interval_lower, upper_sqrt

P3 = third_projection_cap()


class Jet:
    """Taylor coefficients (derivative divided by factorial), intervals."""
    def __init__(self, coeffs):
        self.c = tuple(coeffs) + (I(0),) * (5 - len(coeffs))

    @staticmethod
    def of(x):
        return x if isinstance(x, Jet) else Jet((I(x),))

    def __add__(self, other):
        b = Jet.of(other)
        return Jet(tuple(x + y for x, y in zip(self.c, b.c)))
    __radd__ = __add__

    def __neg__(self):
        return Jet(tuple(-x for x in self.c))

    def __sub__(self, other):
        return self + -Jet.of(other)
    def __rsub__(self, other):
        return Jet.of(other) - self

    def __mul__(self, other):
        b = Jet.of(other)
        return Jet(tuple(sum((self.c[i] * b.c[n-i] for i in range(n+1)), I(0))
                         for n in range(5)))
    __rmul__ = __mul__

    def inv(self):
        out = [self.c[0].inv()]
        for n in range(1, 5):
            out.append(-sum((self.c[i] * out[n-i] for i in range(1,n+1)), I(0))
                       * out[0])
        return Jet(tuple(out))

    def __truediv__(self, other):
        return self * Jet.of(other).inv()

    def derivative(self, n):
        return self.c[n] * factorial(n)


@lru_cache(maxsize=1)
def fourth_projection_cap():
    n = 48
    bounds = []
    for radius in (Q('.78'), Q('.82'), Q('.86'), Q('.9')):
        x = (R/radius)**2
        ratio = x * Q(n+1, n)**6
        assert 0 < ratio < 1
        moment = sum(Q(k**8, (k+1)**2) * x**k for k in range(2,n))
        moment += n**6 * x**n / (1-ratio)
        bounds.append(upper_sqrt(R**2 * ((1-radius**2)**-2-1) * moment))
    return min(bounds)


def phase_derivatives(c, t):
    c = c if isinstance(c,I) else I(c)
    c2 = c*c
    c3, c5, c7 = c2*c, c2*c2*c, c2*c2*c2*c
    t2, t3 = t*t, t*t*t
    d = 1+c2*t2
    d2, d3 = d*d, d*d*d
    d4 = d2*d2
    return (2*c/d,
            -4*c3*t/d2,
            -4*c3/d2+16*c5*t2/d3,
            48*c5*t/d3-96*c7*t3/d4)


def fourth_cap(a, bottom, top):
    assert 0 < a <= Q('.1') and 0 <= bottom <= top <= 1
    t = Jet((I(0,a), I(1)))
    ti, vi = I(0,a), I(bottom,top)
    v = Jet((vi,))
    one = Jet((I(1),))
    square = t*t
    wp = one/2 - (one-v)*(one-square)/(4*(one+v*square))
    wm = (one+square)*(one-v)/(4*(one-v*square))
    wpv = tuple(wp.derivative(n) for n in range(1,5))
    wmv = tuple(wm.derivative(n) for n in range(1,5))
    zero_weight_fourth = -(wpv[3]+wmv[3])
    total = P0*zero_weight_fourth.mag()
    for sign, w, wd in ((1,wp,wpv),(-1,wm,wmv)):
        ph = phase_derivatives(sign, ti)
        pv = phase_derivatives(vi, ti)
        g = tuple(x-y for x,y in zip(ph,pv))
        g0,g1,g2,g3 = g
        w1,w2,w3,w4 = wd
        w0 = w.c[0]
        f1 = 4*w3*g0 + 6*w2*g1 + 4*w1*g2 + w0*g3
        f2 = 6*w2*g0*g0 + 12*w1*g0*g1 + w0*(3*g1*g1+4*g0*g2)
        f3 = 4*w1*g0*g0*g0 + 6*w0*g0*g0*g1
        f4 = w0*g0*g0*g0*g0
        total += P0*w4.mag() + P1*f1.mag() + P2*f2.mag()
        total += P3*f3.mag() + fourth_projection_cap()*f4.mag()
    h3zero = (Q(4,3)*I(bottom,top)*(1-I(bottom,top)*I(bottom,top))*P3).mag()
    return h3zero, total


def point_price(key, plain, conditional, target):
    raw = point_lower52(plain[key], R) if key in plain else Q(-1)
    return reprice(key, raw, conditional.get(key), target, STRIP_START)


def run():
    target, _ = WITNESS
    plain, conditional = records()
    cases = [
        (Q(1,2000), Q(1,1000), Q('.9'), Q('.99999'),
         (Q('.9'),Q('.95'),Q('.99'),Q('.999'),Q('.9999'),Q('.99995'),Q('.99999')),
         (Q(1,2000),Q(3,4000),Q(1,1000))),
        (Q(1,250), Q(81,16000), Q('.949995'), Q('.99999'),
         (Q('.949995'),Q('.975'),Q('.99'),Q('.999'),Q('.9999'),Q('.99995'),Q('.99999')),
         (Q(1,250),Q(145,32000),Q(81,16000))),
    ]
    for left, right, bottom, top, levels, tlevels in cases:
        choices = sorted({a for a,v in plain if v == bottom and a > right and
                          (a,top) in plain and a <= Q('.1')})
        anchors = sorted(set(choices) | {Q(x) for x in
                         ('.001','.0050625','.006','.008','.01','.012','.015','.018','.02','.025',
                          '.03','.04','.06','.08','.1') if Q(x)>right})
        print('Cell',tuple(map(str,(left,right,bottom,top))),flush=True)
        print('Candidate anchors',len(anchors),flush=True)
        for lo,hi in zip(levels,levels[1:]):
            for tl,th in zip(tlevels,tlevels[1:]):
                candidates = []
                for a in anchors:
                    if a <= th:
                        continue
                    b0 = point_price((a,lo), plain, conditional, target)
                    b1 = point_price((a,hi), plain, conditional, target)
                    B = interval_lower(b0,b1,envelope((a,a,lo,hi),1),hi-lo)
                    h30,L=fourth_cap(a,lo,hi)
                    t=I(tl,th)
                    lb=(target+(B-target)*(t*t)/(a*a)
                        -h30*(t*t)*(a-t)/6
                        -L*(t*t)*(a*a-t*t)/24)
                    candidates.append((lb.a,a,B,h30,L))
                best=max(candidates)
                print('Band',lo,hi,'t',tl,th,'floor',float(best[0]),'margin',
                      float(best[0]-target),'exact margin',str(best[0]-target),
                      'tested anchors',len(candidates),'anchor',best[1],'h3',float(best[3]),
                      'L',float(best[4]),flush=True)


if __name__ == '__main__':
    run()
