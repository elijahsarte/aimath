"""OpenAI Codex. Exhaust all subcubic graphs through order five."""
from price_lower_audit import combinations,Q,Random

def solve(A,r):
    n=len(A)
    M=[list(map(Q,row+[b]))for row,b in zip(A,r)]
    for i in range(n):
        assert M[i][i]>0
        for j in range(i+1,n):
            t=M[j][i]/M[i][i]
            for k in range(i,n+1):
                M[j][k]-=t*M[i][k]
    x=[Q(0)]*n
    for i in reversed(range(n)):
        x[i]=(M[i][-1]-sum(a*b for a,b in zip(M[i][:-1],x)))/M[i][i]
    assert all(sum(a*b for a,b in zip(row,x))==b for row,b in zip(A,r))
    return x

def compare():
    rng=Random(2614)
    cases=better=0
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
            q=[rng.randrange(-100,101)for _ in d]
            Wq=[(24+4*k)*x-sum(q)for k,x in zip(d,q)]
            e=[rng.randrange(-4,5)for _ in d]
            r=[x-y for x,y in zip(Wq,e)]
            R=[[24*(i==j)-1+4*(j in neighbors[i])for j in range(n)] for i in range(n)]
            y=solve(R,r)
            budget=sum(t*(u-2*v)+v*w for t,u,v,w in zip(q,Wq,r,y))
            costs=[sum((q[i]-q[j])**2 for j in row)for i,row in enumerate(neighbors)]
            sums=[sum(q[i]-q[j]for j in row)for i,row in enumerate(neighbors)]
            for a in range(4,9):
                price=sum((2016*a-252*a*a)*c+2016//(24+4*k)*(a*t-u)**2
                          for k,c,t,u in zip(d,costs,sums,e)if k)
                assert 0<=price<=2016*budget
                cases+=1
                better+=price>4032*sum(costs)
    print('PASS',cases,better)

if __name__=='__main__':
    assert __debug__
    compare()
