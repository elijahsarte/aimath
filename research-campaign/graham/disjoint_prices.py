"""OpenAI Codex. Exhaust minimal odd tests on equal-length parallel paths."""
from prism_prices import compositions


def price(a):
    # Path r--i--j--x. Return the cheapest inward delivery.
    m = 100
    for i,j in zip(a[1::2],a[2::2]):
        first = min(2,i)
        second = min(2*(2-first),j)
        far = 2*(2*(2-first)-second)
        if far <= a[0]:
            m = min(m,first+second+far)
    return m


def audit(paths,gap):
    n = 2+2*paths
    p = n+gap
    checked = misses = 0
    worst = -100
    witness = None
    for x in compositions(n-1,p+1):
        a = tuple(max(0,2*j-1) for j in x)
        m = price(a)
        assert m <= 8
        extra = m+p-sum(a)
        checked += 1
        misses += extra > 0
        if extra > worst:
            worst,witness = extra,a
    print(paths,gap,checked,misses,worst,witness,flush=True)
    return misses


if __name__=='__main__':
    for d in (2,3,4):
        for gap in (0,1,2):
            assert bool(audit(d,gap)) == (gap==0 or (d==2 and gap==1))
