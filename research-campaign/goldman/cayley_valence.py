"""OpenAI Codex. Exact right-half-plane valence for nonzero real roots."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from cayley_positive import angular_numerator, mul


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def eval_poly(poly, x):
    y = Q(0)
    for a in reversed(poly):
        y = x*y + a
    return y


def remainder(left, right):
    out = list(left)
    while len(out) >= len(right):
        gap = len(out)-len(right)
        ratio = out[-1]/right[-1]
        for i, a in enumerate(right):
            out[i+gap] -= ratio*a
        trim(out)
    return out


def sturm(poly):
    seq = [poly]
    derivative = [i*a for i, a in enumerate(poly)][1:]
    if derivative:
        seq.append(derivative)
        while rest := remainder(seq[-2], seq[-1]):
            seq.append([-a for a in rest])
    return seq


def variation(seq, x):
    signs = [(y > 0) for f in seq if (y := eval_poly(f, x))]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def isolate(phase, real):
    phase_seq, real_seq = sturm(phase), sturm(real)
    limit = Q(2) + max(abs(a/f[-1]) for f in (phase, real) for a in f)
    def walk(lo, hi, lv, hv):
        if lv == hv:
            return
        if lv-hv == 1 and variation(real_seq, lo) == variation(real_seq, hi):
            yield lo, hi
            return
        mid = (lo+hi)/2
        while not eval_poly(phase, mid) or not eval_poly(real, mid):
            mid = (lo+mid)/2
        mv = variation(phase_seq, mid)
        yield from walk(lo, mid, lv, mv)
        yield from walk(mid, hi, mv, hv)
    yield from walk(Q(0), limit, variation(phase_seq, Q(0)), variation(phase_seq, limit))


def valence(roots):
    poly = [Q(1)]
    for a in roots:
        assert a
        poly = mul(poly, [-a, 1])
    inside = sum(a > 0 for a in roots)
    real = trim([(-1)**(i//2)*poly[i]/poly[0] for i in range(0, len(poly), 2)])
    phase = trim([(-1)**(i//2)*poly[i]/poly[0] for i in range(1, len(poly), 2)])
    if not phase:
        return inside
    while not phase[0]:
        phase.pop(0)
    sector = 0 if phase[0] > 0 else -1
    max_sector = sector
    for lo, hi in isolate(phase, real):
        if (eval_poly(phase, lo) > 0) == (eval_poly(phase, hi) > 0):
            continue
        toward_lower = (eval_poly(real, lo) > 0) == (sector % 2 == 0)
        sector += -1 if toward_lower else 1
        max_sector = max(max_sector, sector)
    return inside+max(0, max_sector+1)


def check():
    good = screened = 0
    for p in range(1, 6):
        for roots in combinations_with_replacement([-Q(1), -Q(1,2), Q(1,2), Q(1)], 2*p):
            v = valence(roots)
            assert (p <= v <= 2*p)
            if sum(roots)>0:
                assert v>p
            if min(angular_numerator(roots)) >= 0:
                assert v==p
                screened += 1
            good += v==p
    for p in range(1, 9):
        for m in range(2*p+1):
            # The angular function is (2p-2m) atan(y). Its supremum
            # is zero for m >= p and (p-m) pi otherwise.
            roots = [-Q(1)]*(2*p-m)+[Q(1)]*m
            assert valence(roots) == max(m,p)
    assert valence([Q(1,2),Q(1),-Q(3,4),-Q(3,4)]) == 2
    assert valence([Q(3,4),Q(3,4),-Q(1,2),-Q(1)]) == 3
    print(good, screened)


if __name__ == '__main__':
    check()
