"""Integer and rational checks of the Grunsky split."""
from math import comb
from lifting import D

def catalan(n):
    return comb(2*n,n)//(n+1)

def vec(m):
    return [i*comb(2*m+2,m+1-i)//(m+1) for i in range(1,m+2)]

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def report():
    count=0
    for m in range(1,31):
        v=vec(m)
        w=vec(m-1)
        assert dot(v,v)==catalan(2*m+1)
        assert dot(v,w)==catalan(2*m)
        charges=[]
        norms=0
        for a in range(1,51):
            r=[D(m,m-i,a) for i in range(1,m+1)]
            norm=dot(r,r)
            s=dot(v,r)+int(a==1)
            if a==2: norms=norm
            if a>=2:
                assert s*s*dot(w,w)>=dot(v,w)**2*norm
                assert s*s*dot(w,w)*(norms+1)>=dot(v,w)**2*(norm+1)*norms
            else:
                assert s==norm+1
            charges.append(s)
            assert sum(comb(2*m+a-i-1,a-i)*c for i,c in enumerate(charges,1))==D(2*m,2*m-1,a)
            count+=1
    return count

def multiply(x,y):
    return [sum(x[j]*y[n-j] for j in range(n+1)) for n in range(len(x))]

def formal(q,n):
    # q = psi, allowed arbitrary integer seeds for the formal identity.
    q=q+[0]*(2*n+3-len(q))
    one=[1]+[0]*(2*n+2)
    powers=[one]
    for d in range(n+1): powers.append(multiply(powers[-1],q))
    K=[[0]*(n+1) for _ in range(n+1)]
    K[0][0]=1
    for i in range(1,n+1):
        for j in range(1,n+1):
            K[i][j]=sum(q[a+b]*K[i-a][j-b] for a in range(1,i+1)
                for b in range(1,j+1))
    count=0
    for m in range(1,n+1):
        v=[l*powers[m+1][m+1-l]//(m+1) for l in range(1,m+2)]
        for i in range(1,n+2):
            coeff=powers[m][i+m-1]-sum(
                (powers[d][d-1]//d)*powers[m-d][i+m-d] for d in range(1,m))
            assert coeff==dot(K[i-1],v)
            count+=1
    return count

if __name__=='__main__':
    print(report(),'charge tests')
    print(sum(formal(q,15) for q in ([1,-2,1],[1,1,-1,2,5],[1,0,0,3],
                                       [1,-1,2,-1,3,-1,4])),'transform entries')
