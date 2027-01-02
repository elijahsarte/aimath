"""OpenAI Codex. Improve the transport error by divergence-free tests."""
from disk_credit import hessian, square
from edge_credit import exact, ii, labels, n, one
from mixed_transport import Q, W, candidate, scale, tensor
from random import Random
from sys import argv


def anisotropy(old, delta):
    """The complex traceless symmetric coefficient of J^T A^-1 S."""
    x, y, b = old
    a, d, e = delta
    return ((x+y)*e-b*(a+d) + ii*(x*d-y*a))/2


def disk_bound(new=candidate, multiplier=scale, modes=8):
    records = {}
    labels(records)
    assert len(records) == 672
    total = Q(0)
    rounding = 10**36
    for rec in records.values():
        j, _, (z, orientation, odd) = rec[0]
        p = tuple(next((r for k, r, _ in rec if k == i), 0) for i in range(3))
        assert len(rec) == sum(bool(t) for t in p)
        old = tensor(W, p)
        nxt = tensor(new, p)
        delta = [b-i-exact(multiplier)*(a-i)
                 for a, b, i in zip(old, nxt, (one, one, exact(Q(0))))]
        x, y, b = old
        mean = (x+y)/2
        positive, negative = (mean+one)/2, (mean-one)/2
        pos_power, neg_power = positive, negative
        beta = (x-y)/2+ii*b
        correction = anisotropy(old, delta)
        turn = ii*((-1)**odd)*n[(-orientation-j)%3]
        factor = correction*2*turn*turn
        power = one
        for k, coeff in enumerate(hessian(z, modes)):
            determinant = pos_power-neg_power
            pos_power, neg_power = pos_power*positive, neg_power*negative
            denominator = pos_power-neg_power
            assert determinant.lo() > 0 and denominator.lo() > 0
            g = factor*(coeff.cc() if odd else coeff)
            if k == 0:
                numerator = 2*square(g)
            else:
                numerator = max(Q(0), (determinant*g*g.cc()+power*g*g).lo())
            value = numerator/(2**(2*k+4)*16*(k+1)**2*(k+2)*denominator.hi())
            total += Q(int(value*rounding), rounding)
            power *= -beta/2
            factor *= turn
    return total


def check_anisotropy():
    """Compare the compact identity with direct matrix multiplication."""
    rng = Random(63)
    for _ in range(100):
        x = Q(rng.randrange(1, 40), rng.randrange(1, 40))
        b, a, d, e = [Q(rng.randrange(-40, 40), 11) for _ in range(4)]
        y = (1+b*b)/x
        Ainv = ((y,-b),(-b,x))
        S = ((a,e),(e,d))
        prod = [[sum(Ainv[i][k]*S[k][j] for k in range(2))
                 for j in range(2)] for i in range(2)]
        K = (prod[1],[-t for t in prod[0]])
        real, imag = (K[0][0]-K[1][1])/2, (K[0][1]+K[1][0])/2
        test = anisotropy(*[tuple(map(exact, v)) for v in ((x,y,b),(a,d,e))])
        assert test.lo() <= real <= test.hi()
        diff = test.imag()-exact(imag)*ii.imag()
        assert diff.lo() <= 0 <= diff.hi()


if __name__ == '__main__':
    assert __debug__
    check_anisotropy()
    value = disk_bound()
    assert value > Q('.000000000000004090761376')
    print('Exact cancellation credit', float(value), flush=True)
    if '--full' in argv:
        from mixed_transport import moments, root, metric, perturb, enhanced_gain, cap
        from local_price import paths
        from precision_direct import precise_intervals
        pats, rows = moments()
        intervals = [precise_intervals(path) for path in paths]
        D = perturb(rows, candidate, scale, intervals)-value
        g = metric(pats, candidate)
        diff = scale*root(Q('.000001601083569'), False)-root(D, True)
        assert diff > 0
        gain = enhanced_gain(candidate, intervals)+diff**2/g
        upper = cap(gain)
        print('Exact updated gain and conditional cap', float(gain), float(upper), flush=True)
        assert upper < Q('.471856231711')
