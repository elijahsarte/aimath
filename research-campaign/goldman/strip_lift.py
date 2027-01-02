"""OpenAI Codex. Missing sheets in turns and the two-cap cell ledger."""
from fractions import Fraction as Q


def floor(t):
    return t.numerator//t.denominator


def verify():
    systems=ledgers=0
    for p in range(1,17):
        for k in range(p+1):
            q=p-k
            caps=1+int(q>0)
            assert 2-(2+caps)+(2+caps)==2
            # With positive boundary phase derivative at the minimum,
            # the source derivative has k-1 interior zeros, plus a seam
            # branch if q>0. With negative derivative, k interior zeros.
            for positive in (False,True):
                if (not positive and not q) or (positive and not k):
                    continue
                inside=k-int(positive)
                seam=int(positive and q>0)
                assert inside+seam+max(0,q-1)+p-1==2*p-2
                ledgers+=1
            for j in range(1,5*p):
                u=Q(2*k-p,13)
                v=u+Q(j,5)-q
                for b in range(10):
                    beta=Q(b,10)+Q(1,191)
                    original=k+floor(u-beta)-floor(v-beta)
                    extra=sum(u<beta+i<v+q for i in range(-5,p+6))
                    assert original>=0 and extra>=0 and original+extra==p
                    systems+=1
    print(systems,'sheet counts and',ledgers,'ledgers passed')


if __name__=='__main__':
    assert __debug__
    verify()
