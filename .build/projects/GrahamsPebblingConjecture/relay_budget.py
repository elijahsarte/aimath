"""Enumerate the exact projection of the pentagon arm alternatives.

The inequalities are necessary for failure, not sufficient. A witness
in this projection need not represent a pebbling configuration.
"""


def best(p, n, d, x, y):
    # Maximize a+u where a is the gateway ceiling mass, u the far pair count.
    lo = max(0, p+d+1-x)
    hi = min(p, 2*p-x)
    if lo > hi:
        return None
    # The direct alternative is maximized at the largest feasible a.
    cutoff = 3*p-x-y
    if lo <= cutoff:
        a = min(hi, cutoff)
        direct = (a, x)
    else:
        direct = None
    # The boosted alternative has a+u <= min(x+a,4p-x-y-a).
    end = min(hi, (4*p-x-y-max(0,x-n))//2)
    if end < lo:
        return direct
    a = min(end, max(lo, (4*p-2*x-y)//2))
    boosted = (a, min(x,4*p-x-y-2*a))
    if direct is not None and sum(direct) >= sum(boosted):
        return direct
    return boosted


def raw(p,n,d,x,y):
    return max((a+u for a in range(p+1) for u in range(max(0,x-n),x+1)
                if p+d < x+a <= 2*p
                and (x+y+a <= 3*p or x+y+2*a+u <= 4*p)), default=-1)


def witness(p,n,d):
    for x in range(d+1,2*p+1):
        for y in range(max(x,2*p+d+1-x),2*p+1):
            l = best(p,n,d,x,y)
            r = best(p,n,d,y,x)
            if l and r and 4*p+d < x+y+sum(l)+sum(r):
                return x,y,l,r
    return None


def verify():
    count = 0
    for p in range(1,8):
        for n in range(1,p+1):
            for d in range(p+1):
                for x in range(2*p+1):
                    for y in range(2*p+1):
                        pair = best(p,n,d,x,y)
                        if (sum(pair) if pair else -1) != raw(p,n,d,x,y):
                            raise AssertionError((p,n,d,x,y,pair))
                        count += 1
    print('Checked arm projections',count)
    for p in range(1,81):
        d = 3*p//4
        if witness(p,p,d):
            raise AssertionError((p,d))
        if d and not witness(p,p,d-1):
            raise AssertionError(('Slack',p,d))
    print('Largest example',witness(80,80,59))


if __name__ == '__main__':
    verify()
