"""OpenAI Codex. Telescope the active correction, including the global square."""
from price_resolvent_audit import combinations,Q,Random,solve

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))

def check():
    rng=Random(24023)
    checked=improved=tight=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            neighbors=[set()for _ in range(n)]
            for k,(i,j) in enumerate(pairs):
                if mask>>k&1:
                    neighbors[i].add(j)
                    neighbors[j].add(i)
            d=list(map(len,neighbors))
            if max(d)>3:continue
            active=[i for i in range(n)if d[i]]
            D=[24+4*k for k in d]
            def lap(x):
                return [sum(x[i]-x[j]for j in row)for i,row in enumerate(neighbors)]
            q=[rng.randrange(-100,101)for _ in d]
            Wq=[k*x-sum(q)for k,x in zip(D,q)]
            e=[rng.randrange(-4,5)for _ in d]
            r=[x-y for x,y in zip(Wq,e)]
            R=[[24*(i==j)-1+4*(j in neighbors[i])for j in range(n)] for i in range(n)]
            exact=dot(solve(R,r),r)
            budget=exact+dot(q,Wq)-2*dot(q,r)
            def F(s):
                x=[a+b for a,b in zip(s,q)]
                return exact+sum(v*(dot(row,x)-2*b)for v,row,b in zip(x,R,r))+sum(s)**2
            H=[[R[i][j]+1 for j in active]for i in active]
            l=lap(q)
            g=[4*l[i]-e[i]for i in active]
            minimum=F([0]*n)-dot(g,solve(H,g))
            assert minimum>=0
            a=rng.randrange(4,9)
            h=[Q(a*t-u,b)if k else Q(0)for t,u,k,b in zip(l,e,d,D)]
            u=[v+(1-Q(a,4))*w for v,w in zip(h,q)]
            price=(2*a-Q(a*a,4))*dot(l,q)+sum(k*t*t for k,t in zip(D,h))
            first=price+4*dot(u,lap(u))
            total=first
            assert total+F(h)==budget
            for _ in range(5):
                v=[Q(4*y,k)for y,k in zip(lap(u),D)]
                h=[a+b for a,b in zip(h,v)]
                gain=sum(k*a*a for k,a in zip(D,v))+4*dot(v,lap(v))
                total+=gain
                assert total+F(h)==budget and F(h)>=minimum
                assert gain>=0
                u=v
            improved+=total>first
            tight+=total+minimum==budget
            checked+=1
    print('PASS',checked,improved,tight)
if __name__=='__main__':
    assert __debug__
    check()
