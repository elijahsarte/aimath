"""OpenAI Codex. Exact Goodman margins for an arbitrary pair of normalized powers."""
from fractions import Fraction as Q
from math import comb
from rational_denominator_range import weights


def h(q, n):
    return comb(n+q-1, n-q)


def margin(p, k):
    s = p-k
    return Q(comb(2*p,s),comb(p+k,s))-Q((2*p*(s+1)+p+k)*(p+k+1),(p+k)*(2*p+1))


def passes(p, k):
    return margin(p,k) > 0


def test():
    checked = 0
    for p in range(2,41):
        for k in range(1,p):
            s = p-k
            threshold = Q((2*p*(s+1)+p+k)*(p+k+1),(p+k)*(2*p+1))
            assert s+2-threshold == Q(s*(2*k-1),(p+k)*(2*p+1)) > 0
            first = weights(p,2*p,k,p+1)[1]
            excess = Q(first,2*p)-h(k,p)-Q(h(k,p+1),2*p)
            assert excess == margin(p,k)*Q(k*comb(p+k,s)*(2*p+1),p*(s+1)*(p+k+1))
            for n in range(p+1,3*p+2):
                x = Q(weights(p,2*p,k,n)[1],h(p,n))
                y = Q(h(k,n),h(p,n))
                assert x == Q(k*comb(2*p,s)*(n*n-p*p),p*(n*n-k*k))
                assert x-y-h(k,p) >= excess
                assert Q(h(k,n+1)*h(p,n),h(k,n)*h(p,n+1)) == Q((n+k)*(n+1-p),(n+p)*(n+1-k)) < 1
                checked += 1
    print('row comparisons', checked)
    for p in (4,10,20,40,100,200,500,1000):
        good = [k for k in range(1,p) if passes(p,k)]
        assert good == list(range(1,max(good)+1))
        print('p and last accepted k',p,max(good))


if __name__=='__main__':
    assert __debug__
    test()
