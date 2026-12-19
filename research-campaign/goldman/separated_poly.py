"""OpenAI Codex. Exact coefficient comparison for arbitrary lower polynomials."""
from math import comb
from fractions import Fraction as Q
from separated_powers import h
from rational_denominator_range import weights


def cost(p,j):
    return Q(comb(2*j,j),j)*(h(j,p)+Q(h(j,p+1),2*p))


def supply(p):
    return Q((2*p+1)*comb(2*p,p),p*(p+1)**2)


def simple(p,q):
    return 1<=q and 3*q<=p and (3*q+1)*4**(p-3*q)>=16*p*p


def cutoff(p):
    c=Q(0)
    for q in range(1,p):
        c+=cost(p,q)
        if c>=supply(p):
            return q-1
    return p-1


def test():
    checks=scalar=0
    for p in range(2,71):
        for j in range(1,p):
            b=comb(2*j,j)
            assert b*b*(3*j+1)<=16**j<=b*b*4*j
            a=p+j
            assert comb(a,a//2)**2*(a+1)<=4**a
            lead=Q(2*b*comb(p+j,p-j),p+j)
            assert cost(p,j)==lead*(1+Q(p+j,2*p*(p+1-j)))
            if 3*j<=p:
                assert cost(p,j)<=lead*(1+Q(1,p))
                if j>1:
                    prev=Q(2*comb(2*j-2,j-1)*comb(p+j-1,p-j+1),p+j-1)
                    assert prev/lead==Q(j*j,(p+j-1)*(p-j+1))<=Q(1,8)
            for i in range(1,j+1):
                assert comb(2*j,j-i)*comb(2*p,p)<=b*comb(2*p,p-i)
                assert weights(p,2*p,i,p+1)[1]>=Q(2*p*i*comb(2*p,p-i),comb(2*p,p))*supply(p)
                checks+=1
    print('inverse column checks',checks)
    for p in range(4,301):
        c=0
        for q in range(1,p//3+1):
            c+=cost(p,q)
            if simple(p,q):
                assert c < supply(p)
                scalar+=1
    print('gap checks',scalar)
    for p in (5,10,20,30,40,60,80,100,200,500,1000):
        print('p and largest q',p,cutoff(p))


if __name__=='__main__':
    assert __debug__
    test()
