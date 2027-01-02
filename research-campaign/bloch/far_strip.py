"""OpenAI Codex. Test a distant lift while keeping the selected correction tests."""
from itertools import product

from edge_credit import tensor, Q, one, key
from strip_cover import move, paths
from strip_certs import B, S, n, C, k, ctr, zero, raw_tile
from precision_direct import pi_lo, pi_hi, tail_bound
from shape_path import polynomial, bernstein, certify

BASE = [0, 6336, 9351, 7224, 1121, 3409, 3123, -1219]
PATH = '0212021201210121012101'


def state(word):
    v = zero,0,0,zero
    for i in word:
        v = move(v, int(i))
    return v


def check_contraction(v, side):
    z, s, o, _ = v
    w = z*n[ctr(v[:3])[side]].cc()
    if side == 1:
        w = w.cc()
    center = B(-73*S//100,39*S//100)
    assert (w-center).upper < S//20
    assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper < S//40
    assert 2*(k.hi()-1) < (C.lo()+Q('.68'))**2


def strip_bounds(depth=22, path=PATH, closest=16, overlap_keys=None, with_upper=False):
    start = state(path)
    flat = start[3]
    assert flat.lo()-Q(1,2) >= closest
    for word in paths:
        v = state(word)
        second = move(v,ctr(v[:3])[0])
        for b in (v[3],second[3]):
            assert max(abs(b.lo()), abs(b.hi())) <= Q(7,2)

    z, s, o, _ = start
    raw = raw_tile(z,*reversed(ctr((z,s,o))),o)
    mass = overlap = Q(0)
    tail = Q(0)
    assert Q('.607')**2/(2*((Q('.995')-Q('.607'))*(1-Q('.607')))**2) < 8

    def price(v, word):
        z, _, _, b = v
        u = z*z.cc()
        assert u.lo()>Q('.995')**2 and u.hi()<1
        upper = 8*(1-u.lo())**2
        mixed = any(a.lo() <= Q(7,2) and a.hi() >= -Q(7,2)
                    for a in (b*n[1],b*n[2]))
        if mixed and overlap_keys is not None:
            mixed = key(word)[0] in overlap_keys
        return upper, upper*int(mixed)

    base = tuple(map(int,path))
    mass, overlap = price(start, base)
    for side in (0,1):
        v = start
        word = base
        for _ in range(depth):
            j = ctr(v[:3])[side]
            v = move(v,j)
            word += (j,)
            z, s, o, _ = v
            raw += raw_tile(z,*reversed(ctr((z,s,o))),o)
            a, b = price(v, word)
            mass += a
            overlap += b
        check_contraction(v,side)
        b = v[3]
        # Each projected coordinate moves monotonically toward its end.
        # Check that both projections already avoid the old centroid band.
        step = move(v,ctr(v[:3])[side])[3]-b
        for rot in (n[1],n[2]):
            lo, drift = b*rot, step*rot
            assert (lo.lo()>Q(7,2) and drift.lo()>0) or (lo.hi()<-Q(7,2) and drift.hi()<0)
        radial = (1-(z*z.cc()).lo())**2
        mass += 8*radial/3
        tail += 200*radial
    error = tail+(2*depth+1)*tail_bound
    assert raw.imag().hi() < 0
    variation = -raw.imag().hi()/(2*pi_hi)-error
    assert variation > 0
    if with_upper:
        upper = -raw.imag().lo()/(2*pi_lo)+error
        return (variation,upper), mass, overlap
    return variation, mass, overlap


def price_new(size):
    weights = [*BASE, size*10**6]
    Tnew = tensor(weights,(8,0,0))
    assert Tnew[0].lo() >= 1
    isolated_trace = (Tnew[0]+Tnew[1]).hi()-2
    old_overlap = new_overlap = Q(0)
    for new in (-8,8):
        for slot,i in product((1,2), range(-8,9)):
            old = tuple(i if k==slot else 0 for k in range(3))
            added = (new,0,0)
            combined = (new,old[1],old[2])
            det, diff = polynomial(weights, combined)
            assert all(c.sign()>0 for c in bernstein(det))
            certify(bernstein(diff))
            x,y,b = tensor(weights,combined)
            u,v,c = tensor(weights,old)
            a,d,e = tensor(weights,added)
            residual = [x-u-a+one,y-v-d+one,b-c-e]
            norm = max(max(abs(r.lo()),abs(r.hi()))+max(abs(residual[2].lo()),abs(residual[2].hi()))
                       for r in residual[:2])
            if abs(i) == 8:
                new_overlap = max(new_overlap,norm)
            else:
                old_overlap = max(old_overlap,norm)
    return isolated_trace, old_overlap, new_overlap


def added_gain():
    from mask_table import instances
    records, adjacency = instances()
    support = set(records) | set(adjacency)
    assert max(x*x+3*y*y for x,y,*_ in support) < 400
    variation, mass, overlap = strip_bounds()
    assert mass < Q("2e-12")
    print('strip bounds',*(float(v) for v in (variation,mass,overlap)),flush=True)
    size = Q('0.000001')
    curvature, old_overlap, new_overlap = price_new(size)
    gain = 6*(size*variation-(curvature+new_overlap)*mass-old_overlap*overlap)
    print('additional gain',float(gain),float(old_overlap/size),flush=True)
    assert gain > Q(2)*Q(10)**(-22)
    return gain


if __name__ == '__main__':
    assert __debug__
    added_gain()
