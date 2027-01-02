"""OpenAI Codex. Exact hook supports and missing-coefficient gains."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb
from rational_denominator_range import weights


def monomials(d,m,s):
    product,hook=Counter(),Counter()
    for row in combinations_with_replacement(range(d),m):
        for col in combinations(range(d),s):
            mon=tuple(sorted(row+col))
            product[mon]+=1
            if not col or row[0]<col[0]:
                hook[mon]+=1
    for mon,v in product.items():
        b=len(set(mon))
        assert v==comb(b,s) and hook[mon]==comb(b-1,s)
    return len(product)


def support(d,m,s):
    # Choose the column, the j new indices, then distribute the m−j spare row entries.
    for j in range(max(0,1-s),1+min(m,d-s)):
        count=comb(d,s)*comb(d-s,j)*comb(m+s-1,m-j)
        yield count,Q(j,s+j)


def check():
    assert __debug__
    mon=sum(monomials(d,m,s) for d in range(1,7) for m in range(1,5)
            for s in range(min(d,3)+1))
    cases=0
    for p in range(1,36):
        d,r=2*p,2*p//3
        for s in range(r+1):
            for m in (*range(1,17),p+1,2*p,7*p+3):
                transfer,goodman=weights(p,d,p-s,p+m)
                total=comb(d,s)*comb(d+m-1,m)
                L=Q(m,m+s)
                mu=L*(d-s)/d
                lam=Q(m,m+r)
                assert total*mu==transfer
                assert total*(mu-Q(m*s,d*(d+m-s)))==goodman
                a=list(support(d,m,s))
                assert sum(t for t,y in a)==total
                assert sum(t*y for t,y in a)==transfer
                assert all(0<=y<=L and min(y,lam)>=lam*y/L for t,y in a)
                assert sum(t*abs(y-lam) for t,y in a)<=total*(mu-lam*(d-2*s)/d)<goodman
                cases+=1
    print('monomials',mon,'weights',cases)


if __name__=='__main__':
    check()
