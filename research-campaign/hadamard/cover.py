"""Exact recurrence for vertex covers of off-block entries in an order-23 Gram."""
from fractions import Fraction as F
from functools import lru_cache
from seven import RECORD, blocks, ceiling


@lru_cache(None)
def upper(n,k):
    if k==0:
        return blocks(n)[0][0]
    assert n in (19,21,23) and 1<=k<=n-18
    small=380*upper(n-2,0)
    assert 72*(23*n-72)**(n-1)<small*(n-1)**(n-1)
    z=F(4*(n-2),72)
    assert 0<z<=F(7,6)
    alpha=F(9,10)-z/40
    beta=36+8*z-z*z/4
    assert alpha>0 and beta>0
    return max(small,alpha*upper(n,k-1)+beta*upper(n-2,max(k-2,0)))


def positive(n,k):
    assert n==23 and 1<=k<=5
    return max(380*upper(n-2,0),
               F(4,5)*upper(n,k-1)+64*upper(n-2,max(k-2,0)))


if __name__=='__main__':
    for k in range(1,6):
        print(k,ceiling(upper(23,k)),ceiling(positive(23,k)))
    assert upper(23,5)<RECORD**2<=upper(23,4)
    assert positive(23,4)<RECORD**2<=positive(23,3)
