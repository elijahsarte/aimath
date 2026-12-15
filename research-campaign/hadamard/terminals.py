"""Enumerate terminal two-seven blocks at order 23."""
from two_rows import data
from seven import blocks, det, minor, RECORD, ceiling
from local_search import volume
from math import lcm, isqrt
from itertools import permutations


def enumerate_core(t):
    return enumerate_attachments(t,data)


def enumerate_attachments(t,data):
    A,X,_ = data(t)
    n = len(A)
    B = [[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,n+1))
    D,d = det(A),det(B)
    T = [[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    shifts = range(4,11)
    tests = []
    for a in shifts:
        r=[a]*n
        costs = sorted((q([10*u-a for u in z]),z) for z in X)
        tests.append((costs,q(r)+100*sum(map(sum,T)),r))
    perms = [p for p in permutations(range(n))
             if all(A[p[i]][p[j]]==A[i][j] for i in range(n) for j in range(n))]
    def canonical(rows):
        return min(tuple(sorted((s,tuple(z[i] for i in perm)) for s,z in rows)) for perm in perms)
    out={}
    def search(h,p):
        den = lcm(*(20+4*i for i in p))
        vals = [i*den//(20+4*i) for i in p]
        mass = sum(vals)
        rest = den-mass
        assert rest>0
        costs,c,r = max(tests,key=lambda item:item[0][0][0]*mass-item[1]*den)
        best = costs[0][0]
        base = best*mass-c*den
        common = 100*den*rest
        bound = RECORD**2*(n*d*common)**n
        def enough(loss):
            upper = max(n*d*common-loss,0)
            return h*d*upper**n<bound
        stack = []
        def visit(i,loss):
            if i==len(p):
                z = [a*rest+10*sum(u*x[j] for u,x in zip(vals,stack))
                     for j,a in enumerate(r)]
                if not enough(loss*rest+q(z)):
                    value = volume(A,p,stack,h)
                    if value>=RECORD**2:
                        key=canonical(list(zip(p,stack)))
                        assert out.setdefault(key,value)==value
                return
            for diff,z in costs:
                cost = loss+vals[i]*(diff-best)
                if enough(cost*rest):
                    break
                if i and p[i-1]==p[i] and stack[-1]>z:
                    continue
                stack.append(z)
                visit(i+1,cost)
                stack.pop()
        visit(0,base)
    for j in (2,1,0):
        for h,w,p in blocks(23-n-2*j):
            if h*D*400**j<RECORD**2:
                break
            assert j<2
            a,b = w.numerator,w.denominator
            denom = b*n*d*100
            loss = max(a*costs[0][0]-b*c for costs,c,_ in tests)
            if h*d*400**j*max(denom-loss,0)**n<RECORD**2*denom**n:
                continue
            assert j==0,(t,j,p)
            search(h,p)
    return out


if __name__=='__main__':
    for t in (-1,3,0):
        out=enumerate_core(t)
        assert len(out)=={-1:184,3:70,0:125}[t]
        assert all(isqrt(v)**2!=v for v in out.values())
        print(t,len(out),ceiling(max(out.values())),sum(isqrt(v)**2==v for v in out.values()),flush=True)
