"""OpenAI Codex. Numerical transport search followed by an exact check."""
from math import sqrt
from sys import argv

from edge_credit import ROT, R as WIDTH
from mixed_transport import enhanced_gain, metric, perturb, Q, W, moments, cap, root
from precision_direct import precise_intervals
from local_price import M, paths
from transport import candidate, scale


DIRECTIONS = [(c.approx(), d.approx()) for c, d in ROT]
SINGLETONS = [(i, 0, 0) for i in range(1, len(W))]
ANCHOR = Q('.000001601083569')


def tensor_float(weights, pattern):
    a, b, c, d = 1., 0., 0., 1.
    for label, (x, y) in zip(pattern, DIRECTIONS):
        shear = weights[abs(label)] * (1 if label > 0 else -1) / 10**6
        narrowing = float(WIDTH) * shear**2
        a += -shear*x*y - narrowing*y*y
        b += shear*x*x + narrowing*x*y
        c += -shear*y*y + narrowing*x*y
        d += shear*x*y - narrowing*x*x
    determinant = a*d-b*c
    return (d*d+b*b)/determinant, (a*a+c*c)/determinant, -(c*d+a*b)/determinant


def pairing(matrix, mass, real, imag):
    a, d, b = matrix
    return ((a+d)*mass+(a-d)*real)/2+b*imag


def residual_float(a, b, multiplier):
    x, y, t = a
    u, v, w = (b[0]-1-multiplier*(x-1), b[1]-1-multiplier*(y-1),
               b[2]-multiplier*t)
    return (u*u*y-2*u*w*t+w*w*x, w*w*y-2*w*v*t+v*v*x,
            u*w*y+v*w*x-(u*v+w*w)*t)


def proposals(patterns, rows, strip_intervals):
    from mixed_transport import tensor
    old = {p: tensor_float(W, p) for p in patterns}
    for p, approx in old.items():
        assert all(abs(v-float((r.lo()+r.hi())/2)) < 1e-13
                   for v, r in zip(approx, tensor(W, p)))
    singleton_mass = [(M[i]/10**9, *(float((lo+hi)/2) for lo, hi in reversed(pair)))
                      for i, pair in enumerate(strip_intervals, 1)]
    mixed_mass = [(p, float((mass.lo()+mass.hi())/2),
                   float((G.lo()+G.hi())/2),
                   float((G.imag().lo()+G.imag().hi())/2)/sqrt(3))
                  for p, mass, G in rows]
    terms = {p: [tuple(t if i == j else 0 for i, t in enumerate(p))
                 for j in range(3)] for p, *_ in mixed_mass}

    def integrate(values):
        single = sum(6*pairing(values[p], *m) for p, m in zip(SINGLETONS, singleton_mass))
        extra = 0.
        for p, *m in mixed_mass:
            adjusted = [values[p][i]-sum(values[t][i] for t in terms[p]) for i in range(3)]
            extra += pairing(adjusted, *m)
        return single+extra

    def score(weights, multiplier):
        new = {p: tensor_float(weights, p) for p in patterns}
        trace = max(x*v+y*u-2*b*c for p, (x,y,b) in old.items() for u,v,c in (new[p],))
        g = (trace+sqrt(max(0., trace*trace-4)))/2
        D = max(0., integrate({p:residual_float(old[p], new[p], multiplier) for p in patterns}))
        direct = integrate({p:(1-x,1-y,-b) for p,(x,y,b) in new.items()})
        return direct+max(0., multiplier*sqrt(float(ANCHOR))-sqrt(D))**2/g

    best = score(candidate, float(scale)), candidate, scale
    for t in range(1000, 1081):
        trial = [round(Q(w*t, 1000)) for w in W]
        for delta in (-2, 0, 2, 4):
            m = Q(10*t+delta, 10000)
            value = score(trial, float(m))
            if value > best[0]:
                best = value, trial, m
    return best


if __name__ == '__main__':
    from hodge_transport import disk_bound
    assert __debug__
    patterns, rows = moments()
    strip_intervals = [precise_intervals(path) for path in paths]
    weights = [0, 6336, 9351, 7224, 1121, 3409, 3123, -1219]
    multiplier = Q(207, 200)
    if '--scan' in argv:
        numerical, proposal, proposed_multiplier = proposals(patterns, rows, strip_intervals)
        print('Numerical proposal', numerical, proposal, proposed_multiplier, flush=True)
    g = metric(patterns, weights)
    upper_D = perturb(rows, weights, multiplier, strip_intervals)
    cancellation = disk_bound(weights, multiplier)
    direct = enhanced_gain(weights, strip_intervals)
    for deduction in (Q(0), cancellation):
        difference = multiplier*root(ANCHOR, False)-root(upper_D-deduction, True)
        assert difference > 0
        credit = difference**2/g
        print('Exact deduction, credit, gain and upper bound', float(deduction),
              float(credit), float(direct+credit), float(cap(direct+credit)), flush=True)
        assert cap(direct+credit) < Q('.471856231552')
    if '--far' in argv:
        from far_strip import added_gain
        improvement = added_gain()
        upper = cap(direct+credit+improvement)
        units = 10**28
        whole = (upper.numerator*units+upper.denominator-1)//upper.denominator
        print('Conditional cap with the eighth pair',
              f'{whole//units}.{whole%units:028}', flush=True)
        assert upper < cap(direct+credit)
