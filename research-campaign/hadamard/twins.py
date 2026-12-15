"""Order 23. Rigidity of two pairs of magnitude seven."""
from fractions import Fraction as F
from itertools import product
from seven import VALUES, blocks, det, minor, tangents, RECORD, ceiling


def shifted(A,r=F(1)):
    n = len(A)
    B = [[x-1 for x in row] for row in A]
    assert all(det([row[:k] for row in B[:k]])>0 for k in range(1,n+1))
    d = det(B)
    T = [[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    a = r.numerator
    b = r.denominator
    def length(x):
        return sum((b*y-a)*(b*z-a)*T[i][j] for i,y in enumerate(x)
                   for j,z in enumerate(x))
    u = F(min(map(length,product(VALUES,repeat=n))),b*b)
    v = (1+r*r)*sum(map(sum,T))
    return lambda w: d*(1-(w*u-v)/(n*d))**n


def test(A,r=None):
    n = len(A)
    d = det(A)
    opts = list(tangents(A))
    compare = shifted(A,r) if r else None
    worst = 0
    for j in (2,1,0):
        for h,w,p in blocks(23-n-2*j):
            if 400**j*h*d < RECORD**2:
                break
            assert j<2
            loss = max(w*u-(1-w)*v for u,v in opts)
            assert 0<=loss<n
            cap = d*(1-loss/n)**n
            if compare:
                cap = min(cap,compare(w))
            value = cap*h*400**j
            assert 0<value<RECORD**2, (A,j,p,ceiling(value))
            worst = max(worst,ceiling(value))
    return worst


def verify():
    for x,y in [(7,7),(7,-5)]:
        forbidden = [t for t in VALUES if t != (3 if y==7 else -1)]
        print(x,y,forbidden,max(test([[23,x,y],[x,23,t],[y,t,23]]) for t in forbidden))
    reps = set()
    count = 0
    for x,y,z,t in product(VALUES[:-1],repeat=4):
        if x==y==z==t and x in (-1,3):
            continue
        count+=1
        reps.add(min((x,y,z,t),(y,x,t,z),(z,t,x,y),(t,z,y,x),
                     (x,z,y,t),(y,t,x,z),(z,x,t,y),(t,y,z,x)))
    assert count==79 and len(reps)==19
    maximum = 0
    for x,y,z,t in sorted(reps):
        A = [[23,7,x,y],[7,23,z,t],[x,z,23,7],[y,t,7,23]]
        r = None if x==-5 else (F(17,20) if (x,y,z,t).count(3)==1 else F(1))
        maximum = max(maximum,test(A,r))
    print('disjoint',count,len(reps),maximum)


if __name__=='__main__':
    verify()
