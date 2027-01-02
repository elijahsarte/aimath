"""Exact quadratic residual in the five-row shifted bound, order 23."""
from math import lcm
from itertools import product
from local_search import volume
from wedge_shift import cores,blocks,det,minor,RECORD,ceiling

def census(key,A, threshold=RECORD**2):
    n=5
    B=[[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,6))
    d=det(B)
    D=det(A)
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    # A negative five to a leaf would give two disjoint edges.
    allowed=list(product((-1,3),repeat=5))
    if key[3]!=-5:
        allowed.extend(y for y in product((-1,3),(-1,3),(-5,),(-1,3),(-1,3))
                       if (-1,-1) in (key[0],y[:2]))
    trials=[]
    for r in [(6,6,0,0,0)]:
        cost=sorted((q([10*a-b for a,b in zip(y,r)]),y) for y in allowed)
        trials.append((cost[0][0],q(r)+100*sum(map(sum,T)),r,cost))
    assert D*blocks(14)[0][0]*400**2<threshold
    hits=0
    visits=0
    checks=0
    for j in (1,0):
        for h,w,p in blocks(18-2*j):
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
    return visits,checks,hits

if __name__=='__main__':
    triangles=[(key,A) for key,A in cores() if key[-1]==-5]
    assert len(triangles)==5
    for key,A in triangles:
        # Test a stronger threshold below the record.
        threshold=(659100000*2**22)**2
        assert threshold<RECORD**2
        result=census(key,A,threshold)
        assert result==(0,0,0)
        print(key,result,flush=True)
