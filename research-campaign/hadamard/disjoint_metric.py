"""Adaptive metric for terminal block enumeration, one seven and one negative five."""
from wedge_metric import adj
from disjoint_reverse import data,terminal_matrix,adjugate,inspect_column
from itertools import product,permutations
from math import lcm,isqrt
from seven import blocks,det,RECORD
from local_search import volume

def trial(A,a,b):
    n=len(A)
    x=[0]*n
    M=[[0]*n for i in range(n)]
    allowed=list(product((-1,3),repeat=n))
    for t in range(1,101):
        z=(b-a)*t
        r=[-a*u for u in x]
        f=b*t*z
        B=[[f*A[i][j]-a*z*M[i][j]-r[i]*r[j] for j in range(n)] for i in range(n)]
        d,T=adj(B)
        def q(y):
            return sum(v*w*c for v,row in zip(y,T) for w,c in zip(y,row))
        costs=sorted((q([z*u-v for u,v in zip(y,r)]),y) for y in allowed)
        y=costs[0][1]
        x=[u+v for u,v in zip(x,y)]
        M=[[w+u*v for w,v in zip(row,y)] for u,row in zip(y,M)]
    tr=sum(u*v for p,s in zip(A,T) for u,v in zip(p,s))
    return d,q,z,r,tr*z*z+q(r),costs

def terminals(A):
    D=det(A)
    d,q,z,r,base,costs=trial(A,64,100)
    minimum=costs[0][0]
    perms=[p for p in permutations(range(4))
           if all(A[i][j]==A[p[i]][p[j]] for i in range(4) for j in range(4))]
    out={}
    visits=0
    for h,w,p in blocks(19):
        if h*D<RECORD**2: break
        den=lcm(*(20+4*i for i in p))
        vals=[i*den//(20+4*i) for i in p]
        mass=sum(vals)
        rest=den-mass
        assert rest>0
        target=RECORD**2*d**3*(4*z*z*den*rest)**4
        def reject(u):
            return h*max(u,0)**4<target
        stack=[]
        def visit(i,trace):
            nonlocal visits
            if i==len(p):
                visits+=1
                vec=[a*rest+z*sum(u*y[k] for u,y in zip(vals,stack))
                     for k,a in enumerate(r)]
                if not reject(trace*rest-q(vec)):
                    v=volume(A,p,stack,h)
                    if v>=RECORD**2:
                        key=min(tuple(sorted((s,tuple(y[i] for i in perm)) for s,y in zip(p,stack))) for perm in perms)
                        assert out.setdefault(key,v)==v
                return
            for price,y in costs:
                new=trace-vals[i]*(price-minimum)
                if reject(new*rest): break
                if i and p[i-1]==p[i] and y<stack[-1]: continue
                stack.append(y)
                visit(i+1,new)
                stack.pop()
        visit(0,base*den-minimum*mass)
    return visits,out

EXPECTED={
    (-1,-1,-1,-1):(735371,3006,[]),
    (-1,3,-1,3):(770983,2097,[(2789212160000000,20),(2791833600000000,0)]),
}


if __name__=='__main__':
    assert set(EXPECTED)<=set(dict(data()))
    for key,A in data():
        if key not in EXPECTED: continue
        visits,out=terminals(A)
        print(key,visits,len(out),flush=True)
        squares=[]
        for rows,V in out.items():
            if isqrt(V)**2!=V: continue
            G=terminal_matrix(key,rows,lambda _: (A,None,None))
            value,T=adjugate(G)
            assert value==V
            number=inspect_column(G,V,T,[1]*4+[s for s,y in rows])
            print(isqrt(V),number,flush=True)
            squares.append((isqrt(V),number))
        assert (visits,len(out),sorted(squares))==EXPECTED[key]
