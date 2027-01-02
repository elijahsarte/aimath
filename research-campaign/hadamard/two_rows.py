"""Joint attachments to a double-seven pattern."""
from itertools import product, combinations_with_replacement, permutations
from extensions import claim, cores
from seven import det, minor, blocks, RECORD, ceiling
from math import lcm
from local_search import volume
from functools import lru_cache

@lru_cache(None)
def data(t):
    core = next([row[:-1] for row in A[:-1]] for s,A in cores() if t==s)
    n = len(core)
    perm = [p for p in permutations(range(n))
            if all(core[p[i]][p[j]]==core[i][j] for i in range(n) for j in range(n))]
    def image(p,x):
        return tuple(x[i] for i in p)
    X = [x for x in product((-1,3),repeat=n) if claim(t,min(image(p,x) for p in perm))]
    reps = sorted(set(min(tuple(sorted((image(p,x),image(p,y)))) for p in perm)
                      for x,y in combinations_with_replacement(X,2)))
    return core,X,reps


def attach(core,x,y,z):
    return [a+[u,v] for a,u,v in zip(core,x,y)]+[list(x)+[23,z],list(y)+[z,23]]


def verify_case(t,x,y):
    core, X, _ = data(t)
    A = attach(core,x,y,-5)
    n = len(A)
    B = [[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,n+1))
    D,d = det(A),det(B)
    T = [[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    cols = [z+(a,b) for z in X for a,b in product((-5,-1,3),repeat=2)]
    shifts = [[a]*len(core)+[b if 3 not in z else c for z in (x,y)]
              for a,b,c in ((500,100,500),(800,200,600),(700,200,700),(1000,1000,1000))]
    exceptional = t==-1 and 3 not in x+y
    if exceptional:
        shifts.append([425]*4+[50]*2)
    if t==-1 and x+y==(-1,)*7+(3,):
        shifts.append([420,420,570,570,40,300])
    tests = []
    for r in shifts:
        costs = sorted((q([1000*a-b for a,b in zip(z,r)]),z) for z in cols)
        tests.append((costs,q(r)+1000000*sum(map(sum,T)),r))
    leaves = exact = 0
    highest = 0

    def search(h,p):
        nonlocal leaves,exact,highest
        den = lcm(*(20+4*i for i in p))
        vals = [i*den//(20+4*i) for i in p]
        mass = sum(vals)
        rest = den-mass
        assert rest>0
        costs,c,r = tests[-1]
        best = costs[0][0]
        base = best*mass-c*den
        common = 1000000*den*rest
        def enough(loss):
            upper = max(n*d*common-loss,0)
            return h*d*upper**n<RECORD**2*(n*d*common)**n
        stack = []
        def visit(i,loss):
            nonlocal leaves,exact,highest
            if i==len(p):
                leaves += 1
                z = [a*rest+1000*sum(u*x[j] for u,x in zip(vals,stack))
                     for j,a in enumerate(r)]
                if not enough(loss*rest+q(z)):
                    exact += 1
                    value = volume(A,p,stack,h)
                    highest = max(highest,ceiling(value))
                    assert value<RECORD**2,(A,p,stack)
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

    for j in (3,2,1,0):
        for h,w,p in blocks(23-n-2*j):
            if h*D*400**j<RECORD**2:
                break
            assert j<3
            a,b = w.numerator,w.denominator
            denom = b*n*d*1000000
            loss = max(a*costs[0][0]-b*c for costs,c,_ in tests)
            if h*d*400**j*max(denom-loss,0)**n<RECORD**2*denom**n:
                continue
            assert exceptional and j==0,(t,x,y,j,p)
            search(h,p)
    return leaves, exact, highest


if __name__=='__main__':
    for t,size,count in [(-1,8,14),(3,4,7),(0,6,13)]:
        core,X,reps=data(t)
        assert len(X)==size and len(reps)==count
        for x,y in reps:
            leaves,exact,highest = verify_case(t,x,y)
            if leaves:
                print('residual checks, exact determinants, largest exact cap',
                      leaves,exact,highest,flush=True)
        print('core',t,'representatives',count,flush=True)
