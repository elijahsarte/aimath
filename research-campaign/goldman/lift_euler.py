"""Exact scalar, kernel and column checks for lift_euler.md by OpenAI Codex."""
from fractions import Fraction as Q
from math import comb

from reciprocal import goodman


def bounds(t):
    H = 1/(1-8*t)-4*t-39*t*t
    first = 8/(1-8*t)**2-4-78*t
    second = 128/(1-8*t)**3-78
    W = H+t*first
    assert H < 2 and W < 2
    A = 1+(2*W*H-2-24*t)/((2-H)*(2-W))
    L = t*first/(2-H)
    diff = (first+t*second)/(2-H)+t*first**2/(2-H)**2
    return A,L/t-4,(diff*A-4)/2


def checks():
    t = Q(3,2048)
    R = Q(1,32)
    A,L,J = bounds(t)
    B = bounds(R)[0]
    assert B < 3 and t/R < Q(1,4)
    assert 4*Q(5,4)**3 < 8
    for n in (3,4):
        C = Q(comb(2*n+2,n+1),n+2)
        assert (8**n/C-1-n**3)**2 >= 2*n**3 and 8**n/C > 1+n**3
    assert L < Q(1,8)
    assert 2/(1-2*L) < 3
    assert J+4*t*B/(2*2048*R**2) < Q(1,8)
    assert Q(3,8)**2 < Q(3,4)*Q(7,8)
    print('exact bounds for L and J tails', L, J+4*t*B/(2*2048*R**2))


def test_kernel(c, N=8):
    """Finite rational series. The input c is phi(z)/z, with c[0]=1."""
    assert len(c)>N and c[0]==1
    def prod(a,b):
        return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N+1)]
    def inv(a):
        out = [1]
        for k in range(1,N+1):
            out.append(-sum(a[i]*out[k-i] for i in range(1,k+1)))
        return out
    def power(a,p):
        b = [1]+[0]*N
        for _ in range(p):
            b = prod(b,a)
        return b
    psi = inv(c)
    L = prod([k*c[k] for k in range(N+1)],psi)
    # bivariate arrays indexed by w then z
    keys = [(i,k-i) for k in range(N+1) for i in range(k+1)]
    D = {(i,j):sum(c[h]*c[i+j-h] for h in range(i+1)) for i,j in keys}
    A = {}
    for i,j in keys:
        A[i,j] = (i+1)*c[i]*c[j]-sum(D[h,l]*A[i-h,j-l]
            for h in range(i+1) for l in range(j+1) if h+l)
    assert A[0,0]==1 and A[1,0]==A[0,1]==0
    assert all(sum(A[i,k-i] for i in range(k+1))==0 for k in range(1,N+1))
    E = {(i,j):(i+j+1)*sum(A[i-h,j+1+h] for h in range(i+1))
         for i,j in keys if i+j<N}
    T = {(i,j):sum(A[i-h,j-l]*L[h+l+1] for h in range(i+1)
         for l in range(j+1)) for i,j in E}
    count=0
    for p in range(1,N+1):
        U,V=power(c,p),power(psi,p)
        for k in range(min(p,N)):
            j=p-k
            for l in range(1,N-k+1):
                n=p+l
                # Column from direct inversion by Lagrange.
                column=sum(Q(j,j+i)*power(psi,j+i)[i]*power(c,j+i)[n-j-i]
                           for i in range(k+1))
                via=sum((p*T[u,v]+E[u,v])*V[k-u]*U[l-1-v]
                        for u in range(k+1) for v in range(l))
                assert via == (k+l)*column
                if c==list(range(1,N+2)):
                    assert column==(-1)**k*goodman(p,k,l)
                count+=1
    return count


if __name__=='__main__':
    checks()
    print(sum(test_kernel(c) for c in (list(range(1,10)),[1,-2,3,0,1,4,-7,8,9],
          [1]+[Q((-1)**i,2*i+1) for i in range(1,9)])), 'exact kernel identities')
