"""Exact block trace certificate for forbidden core attachments."""
from itertools import product
from math import lcm
from extensions import cores, claim, passes_triangle
from seven import det, minor, blocks, VALUES, RECORD, tangents

# Scaled shift coordinates, found heuristically. All checks below are exact.
SHIFTS = {
    (-1,(-1,3,-1,3)):(750,750,750,750,1000),
    (-1,(-1,3,3,3)):(758,758,842,842,842),
    (3,(-1,-1,-1,3)):(917,917,917,917,760),
    (0,(3,-1,-1)):(921,921,921,830),
}


def assess(A,r):
    n = len(A)
    B = [[x-1 for x in row] for row in A]
    assert len(r)==n and all(det([row[:k] for row in B[:k]])>0 for k in range(1,n+1))
    d = det(B)
    T = [[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    X = sorted((q([1000*a-b for a,b in zip(x,r)]),x)
               for x in product(VALUES[:-1],repeat=n))
    best = X[0][0]
    c = q(r)+1000000*sum(map(sum,T))
    leaves = 0

    def test(h,p):
        den = lcm(*(20+4*i for i in p))
        vals = [i*den//(20+4*i) for i in p]
        mass = sum(vals)
        rest = den-mass
        assert rest>0
        base = best*mass-c*den
        common = 1000000*den*rest
        def enough(loss):
            upper = max(n*d*common-loss,0)
            return h*d*upper**n<RECORD**2*(n*d*common)**n
        if enough(base*rest):
            return
        stack = []
        def visit(i,loss):
            nonlocal leaves
            if i==len(p):
                leaves += 1
                z = [a*rest+1000*sum(u*x[j] for u,x in zip(vals,stack))
                     for j,a in enumerate(r)]
                assert enough(loss*rest+q(z)),(A,p,stack)
                return
            for diff,x in X:
                cost = loss+vals[i]*(diff-best)
                if enough(cost*rest):
                    break
                if i and p[i-1]==p[i] and stack[-1]>x:
                    continue
                stack.append(x)
                visit(i+1,cost)
                stack.pop()
        visit(0,base)

    opts = list(tangents(A))
    D = det(A)
    for j in (2,1,0):
        for h,w,p in blocks(23-n-2*j):
            if h*D*400**j<RECORD**2:
                break
            assert j<2
            loss = max(w*u-(1-w)*v for u,v in opts)
            assert loss<n
            if h*D*400**j*(1-loss/n)**n<RECORD**2:
                continue
            assert j==0
            test(h,p)
    return leaves


def verify():
    total = triangles = survivors = leaves = 0
    for t,A in cores():
        total += 1
        c = tuple(A[-1][:-1])
        if not passes_triangle(c):
            triangles += 1
            continue
        if claim(t,c):
            survivors += 1
            continue
        print(t,c,flush=True)
        leaves += assess(A,SHIFTS.get((t,c),(1000,)*len(A)))
    assert (total,triangles,survivors,leaves)==(60,30,11,174)
    print(total,triangles,survivors,leaves)


if __name__=='__main__':
    verify()
