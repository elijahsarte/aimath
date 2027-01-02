"""Reverse cloning for one seven and one disjoint negative five."""
from math import lcm,isqrt
from itertools import permutations
from disjoint_match import CHECK
from lone import inspect_column
from reverse import groups,terminal_matrix,adjugate,binary_predecessors,maximum_clone
from itertools import product
from local_search import volume
from disjoint_shift import data,blocks,det,minor,RECORD,ceiling

def census(A, threshold=RECORD**2):
    n=4
    B=[[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,5))
    d=det(B)
    D=det(A)
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    allowed=list(product((-1,3),repeat=4))
    perms=[p for p in permutations(range(4))
           if all(A[i][j]==A[p[i]][p[j]] for i in range(4) for j in range(4))]
    out={}
    trials=[]
    for r in product((4,5,6,7,8,9,10),repeat=n):
        cost=sorted((q([10*a-b for a,b in zip(y,r)]),y) for y in allowed)
        trials.append((cost[0][0],q(r)+100*sum(map(sum,T)),r,cost))
    assert D*blocks(15)[0][0]*400**2<threshold
    hits=0
    visits=0
    checks=0
    for j in (1,0):
        for h,w,p in blocks(19-2*j):
            if h*D*400**j<threshold:
                break
            den=lcm(*(20+4*i for i in p))
            vals=[i*den//(20+4*i) for i in p]
            mass=sum(vals)
            rest=den-mass
            assert rest>0
            base,c,r,cost=max(trials,key=lambda t:t[0]*mass-t[1]*den)
            whole=n*d*100*den*rest
            target=threshold*whole**n
            def reject(loss):
                return h*d*400**j*max(0,whole-loss)**n<target
            init=base*mass-c*den
            if reject(init*rest):
                continue
            assert j==0
            stack=[]
            def visit(i,loss):
                nonlocal visits,hits,checks
                if i==len(p):
                    visits+=1
                    z=[a*rest+10*sum(u*y[k] for u,y in zip(vals,stack))
                       for k,a in enumerate(r)]
                    if not reject(loss*rest+q(z)):
                        checks+=1
                        v=volume(A,p,stack,h)
                        if v>=threshold:
                            hits+=1
                            key=min(tuple(sorted((s,tuple(y[i] for i in perm)) for s,y in zip(p,stack))) for perm in perms)
                            assert out.setdefault(key,v)==v
                    return
                for price,y in cost:
                    f=loss+vals[i]*(price-base)
                    if reject(f*rest):
                        break
                    if i and p[i-1]==p[i] and y<stack[-1]:
                        continue
                    stack.append(y)
                    visit(i+1,f)
                    stack.pop()
            visit(0,init)
    return out,allowed

def verify(key,A):
    out,allowed=census(A)
    print(key,len(out),sum(isqrt(V)**2==V for V in out.values()),flush=True)
    counts={}
    seen=set()
    def visit(G,V,old,depth):
        identifier=tuple(map(tuple,G))
        if identifier in seen: return
        total,M=adjugate(G)
        assert V==total>=RECORD**2
        if maximum_clone(G,M,V,4)!=old: return
        counts[depth]=counts.get(depth,0)+1
        seen.add(identifier)
        if isqrt(V)**2==V:
            classes=[[i] for i in range(4)]+groups(G,4)
            perm=[i for g in classes for i in g]
            def reorder(B):
                return [[B[i][j] for j in perm] for i in perm]
            number=inspect_column(reorder(G),V,reorder(M),list(map(len,classes)))
            print("square",depth,isqrt(V),number,flush=True)
        for H,new in binary_predecessors(G,V,allowed,M,True):
            assert RECORD**2<=new<V
            visit(H,new,V,depth+1)
    for rows,V in out.items():
        visit(terminal_matrix(key,rows,lambda _: (A,allowed,None)),V,V,0)
    return counts

if __name__=='__main__':
    assert 69*(529-69)**22<22**22*RECORD**2
    key=(-1,-1,-1,3)
    assert key in CHECK
    counts=verify(key,dict(data())[key])
    assert counts=={0:69}
    print(counts)
