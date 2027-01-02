"""Exact tail-budget checks. D takes deficit and row offset."""
from fractions import Fraction as Q
from lifting import D

def weights(P=25,J=24):
    count=0
    for p in range(2,P+1):
        for k in range(1,p):
            for j in range(1,J+1):
                # Costs for one unit of |psi_i|. The residual for i>k
                # is paid directly from j+k-i+1, including k=1.
                def cost(i):
                    if i>k: return max(0,j+k-i+1)
                    return sum((j-a+1)*D(p-1,k-i,a) for a in range(1,j+1))
                U=cost(1)
                V=cost(2)
                assert V<=2*U
                for i in range(2,j+k+1):
                    assert 2*cost(i)<=i*V
                    count+=1
                assert D(p,k,j)==cost(0)+2*U+V
    return count

def nonrational(P=8,J=25):
    # phi=z/q, q=1+sum_{i>=2} z^i/i!; variation e-1, l1 tail e-2.
    from math import factorial
    N=P+J
    q=[Q(1),Q(0)]+[Q(1,factorial(i)) for i in range(2,N+1)]
    h=[Q(1)]
    for i in range(1,N+1):
        h.append(-sum(q[j]*h[i-j] for j in range(1,i+1)))
    cols=[[Q(1)]+[Q(0)]*N]
    checks=0
    for p in range(1,P+1):
        cols.append([Q(0)]+[sum(h[j]*cols[-1][i-j] for j in range(i+1))
                            for i in range(N)])
        for t in range(1,p+1):
            f=[Q(0)]*(N+1)
            for l in range(1,p+1):
                mul=int(l==t)-f[l]
                f=[a+mul*b for a,b in zip(f,cols[l])]
            for j in range(1,J+1):
                assert abs(f[p+j])<=D(p,p-t,j)
                checks+=1
    return checks

if __name__=='__main__':
    print(weights(),'budget comparisons',nonrational(),'nonrational entries')
