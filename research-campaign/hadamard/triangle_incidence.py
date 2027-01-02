"""OpenAI Codex. Condition four-cycle prices on the local triangle count."""
from triangle_radau import bounds, cache, Counter, comb, exp_lower
from triangle_vertex_pair import check


def collision(n, boxes):
    if not n:
        return 0
    q, r = divmod(n, boxes)
    return boxes*comb(q, 2)+r*q


@cache
def curve(d, h, k, mu):
    vals = []
    for t in range(comb(d, 2)+1):
        # The 2t incidences within the neighborhood end at d vertices.
        # All other two-step paths end outside the closed neighborhood.
        f = collision(2*t, d) + collision(max(0, h-d-2*t), 22-d)
        candidates = [x+(g+mu)*f for x,g in bounds(d,h,t,k) if d <= 1 or g <= -mu]
        vals.append(min(candidates))
    return vals


@cache
def cap(d, h, k, mu, la):
    return max(x-t*la for t,x in enumerate(curve(d,h,k,mu)) if 2*t <= h-d)


def incidence(K,row,F,k):
    dh = Counter((len(v),sum(K[j][1] for j in v)) for v in row)
    budgets = []
    for m in ((0,220,260,288,310) if F else (0,)):
        mu = m*10**6
        lo, hi = 2800, 3800
        def test(t):
            la = t*10**6
            return sum(w*cap(d,h,k,mu,la) for (d,h),w in dh.items())+15*la-4*F*mu
        while hi > lo:
            mid = (lo+hi)//2
            if test(mid) < test(mid+1):
                hi = mid
            else:
                lo = mid+1
        budgets.append(test(lo))
    return exp_lower(min(budgets))


if __name__ == '__main__':
    assert __debug__
    for i in (9,14):
        count = check(i,incidence)
        assert count['new'] == {9:4588,14:3864}[i]
        assert count['adaptive'] >= {9:4970,14:3866}[i]
