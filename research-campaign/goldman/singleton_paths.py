"""Rational certificates for singleton_paths.md, second excess row."""
from fractions import Fraction as Q
from math import comb, prod

from reciprocal import goodman


def inverse(j, s):
    q, r = divmod(j * comb(2*j + 2*s, s), j+s)
    assert not r
    return q


def avoided(j, s):
    """Probability of no singleton jumps, using independent internal cuts."""
    if s == 1:
        return Q(0)
    absent, present = Q(1), Q(0)
    for r in range(1, s):
        cut = Q(2*(j+r), 2*j+s+r)
        absent, present = ((absent+present)*(1-cut),
                           absent*cut if 1 < r < s-1 else Q(0))
    return absent + present


def moments(j, s):
    """Direct path summation with jumps >= 2, recording sum of squared sizes."""
    a, b = [Q(0)]*(s+1), [Q(0)]*(s+1)
    a[s] = Q(1)
    for h in reversed(range(s)):
        w = Q(2*(j+h), s-h)
        for t in range(h+2, s+1):
            a[h] += w*a[t]
            b[h] += w*(b[t]+(t-h)**2*a[t])
    assert a[0] == inverse(j, s)*avoided(j, s)
    return a[0], b[0]


def small():
    ratios = []
    for s in range(2, 14):
        j = 2 if s == 2 else 1
        a, b = moments(j, s)
        c = (s-1)*2**s*comb(j+s-1, s)
        assert c >= 2*a+b
        ratios.append((2*a+b)/c)
    return max(ratios)


def large():
    ratios = []
    for s in range(14, 200):
        ratio = Q(8*s*s*inverse(1, s), inverse(1, s-1))
        ratio *= avoided(1, s)/(1-avoided(1, s-1))
        assert ratio < 1
        ratios.append(ratio)
    assert 32*203**2*Q(5, 9)**50 < Q(1, 2)
    assert Q(207, 203)**2*Q(5, 9) < 1
    assert Q(5, 9)**49 < Q(1, 2)
    return max(ratios)


def check_paths(j, d):
    """Enumerate ordered cuts independently of both dynamic programs."""
    total = bad = moment = marked = surplus = Q(0)
    n = j+d
    for bits in range(1 << (d-1)):
        cuts = [0]+[i for i in range(1, d) if bits & (1 << (i-1))]+[d]
        mass = prod(Q(2*(j+h), d-h) for h in cuts[:-1])
        total += mass
        sizes = [t-h for h, t in zip(cuts, cuts[1:])]
        if 1 not in sizes:
            bad += mass
            moment += mass*sum(k*k for k in sizes)
            continue
        cost = Q(0)
        for i, k in enumerate(sizes):
            if k == 1:
                deletion = Q(n-1, j+cuts[i])
                deletion *= prod(Q(j+h-1, j+h) for h in cuts[i+1:-1])
                assert deletion >= 1
                cost += deletion
        marked += mass*cost
        if sizes.count(1) >= 2:
            assert cost >= 2
            surplus += mass*cost/2
        if len(sizes) == d:
            assert cost == d
    assert (bad, moment) == moments(j, d)
    assert total == inverse(j, d)
    assert marked == 2*(n-1)*inverse(j, d-1)
    assert surplus == marked*(1-avoided(j, d-1))/2
    assert marked-total == goodman(n-2, d-2, 2)
    return 1 << (d-1)


if __name__ == '__main__':
    print('Small degrees, worst charge ratio', small())
    print('Large finite range, worst charge ratio', large())
    print(sum(check_paths(j, d) for j in (1, 2, 7, 23) for d in range(2, 12)),
          'marked path checks')
