"""Exact finite regression for the local stream-function proof in flux.md."""
from fractions import Fraction as Q
from itertools import product


def tensor(d):
    a,b,c,e=d
    det=a*e-b*c
    assert det>0
    return (Q(e*e+b*b,det),-Q(a*b+c*e,det),Q(a*a+c*c,det))


def apply(t,x):
    a,b,c=t
    p,q=x
    return a*p+b*q,b*p+c*q


def transpose(d,x):
    a,b,c,e=d
    p,q=x
    return a*p+c*q,b*p+e*q


def dot(x,y):
    return sum(p*q for p,q in zip(x,y))


def turn(x):
    return -x[1],x[0]


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def run():
    assert __debug__
    count=0
    for d in product(range(-2,3),repeat=4):
        a,b,c,e=d
        if a*e<=b*c:
            continue
        t=tensor(d)
        p,q,r=t
        assert p*r-q*q==1
        for v in product(range(-2,3),repeat=2):
            assert apply(t,transpose(d,turn(v)))==turn(transpose(d,v))
            x=turn(v)
            f=sub(apply(t,x),x)
            assert dot(f,apply((r,-q,p),f))==(p+r-2)*dot(x,x)
            count+=1
    sharp=0
    for s,w,h in product(range(51),repeat=3):
        if s*s<=s*w+h*(s+w):
            assert s<=w+2*h
            sharp+=1
    print(count,sharp)


if __name__=='__main__':
    run()
