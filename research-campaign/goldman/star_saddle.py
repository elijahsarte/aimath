"""OpenAI Codex. Exact Koebe saddle normalizations and bounded-row certificates."""
from math import comb, factorial, prod
from fractions import Fraction as Q

def partitions(total,least=1):
    if total==0:
        yield ()
        return
    for j in range(least,total+1):
        for tail in partitions(total-j,j):
            yield (j,)+tail

def rows(m):
    # Polynomial in p with Koebe specialization and coefficient bounds on
    # the difference of the squared moduli, each divided by e.
    a=[Q(0)]*(m+1)
    b=a.copy()
    for indices in partitions(m):
        k=len(indices)
        weight=Q(1,prod(factorial(indices.count(i)) for i in set(indices)))
        a[k]+=weight*prod(Q(2,i) for i in indices)
        # |Re L_i| <= 2/i+2i² and |Im L_i| <= 2*4^i sqrt(e).
        # The coefficient envelope for each product includes the Koebe
        # value, real changes and all imaginary terms, without their e factors.
        b[k]+=weight*prod(Q(2,i)+2*i*i+2*4**i for i in indices)
    assert a[-1]==Q(2**m,factorial(m))
    for p in range(1,m+3):
        assert sum(c*p**k for k,c in enumerate(a))==comb(2*p+m-1,m)
    # Every product in the real difference contains a changed real factor
    # or at least two imaginary factors. Only the leading term is separate.
    budget=(sum(b)**2-b[-1]**2)/a[-1]**2
    assert budget>=0
    return int(budget)+1

def check():
    n=0
    for p in range(1,41):
        for m in range(1,61):
            v=Q(m,2*p+m)
            assert 2*v/(1-v)==Q(m,p)
            assert (1-v)*comb(2*p+m,m)==comb(2*p+m-1,m)
            assert 2*p*v==m*(1-v)
            assert 2/(1-v)+2*v/(1-v)**2==2/(1-v)**2
            n+=1
    cutoffs=[rows(m) for m in range(1,15)]
    assert cutoffs[0]==1
    print('normalizations',n,'bounded-row cutoffs',cutoffs)

if __name__=='__main__':
    assert __debug__
    check()
