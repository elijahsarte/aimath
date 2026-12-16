"""Compare the direct and positive reciprocal kernels with integer arithmetic."""
from math import factorial

def goodman(p,k,j):
    n=p+j
    l=p-k
    q,r=divmod(2*l*factorial(n+p),
               factorial(p+l)*factorial(p-l)*factorial(n-p-1)*(n*n-l*l))
    assert r==0
    return q

def trial(pairs,L,J=60):
    tau=pairs[0][0]*pairs[0][1]
    Q=[1]
    old={}
    count=0
    for p,(u,v) in enumerate(pairs,1):
        assert max(abs(u),abs(v))<=L and u*v==tau
        sig=u+v
        Q=[sum(a*Q[i-t] for t,a in enumerate((1,-sig,tau)) if 0<=i-t<len(Q))
           for i in range(len(Q)+2)]
        assert all(Q[p+h]==tau**h*Q[p-h] for h in range(p+1))
        A=[1]
        for n in range(1,J+p+1):
            A.append(-sum(Q[i]*A[n-i] for i in range(1,min(n,2*p)+1)))
        h=[1]
        for j in range(1,J+1):
            h.append(u*h[-1]+v**j)
        current={}
        for j in range(1,J+1):
            for k in range(p+1):
                direct=(-1)**k*(
                    sum(Q[i]*A[j+k-i] for i in range(k+1))
                    +sum(tau**i*Q[k-i]*A[j-i] for i in range(1,min(j,k)+1)))
                if k==p:
                    assert direct==0
                else:
                    recur=sum(h[r]*(old.get((j-r,k),0)
                        +sig*old.get((j-r,k-1),0)+tau*old.get((j-r,k-2),0))
                        for r in range(j))
                    if k==0:
                        recur+=h[j]
                    if k==1:
                        recur+=tau*h[j-1]
                    assert direct==recur
                    D=goodman(p,k,j)
                    assert abs(direct)<=D*L**(j+k)
                    if L==1 and u==v==1 and all(a==b==1 for a,b in pairs):
                        assert direct==D
                    count+=1
                current[j,k]=direct
        old=current
    return count

if __name__=='__main__':
    total=trial([(1,1)]*12,1)
    total+=trial([(1,12),(-2,-6),(3,4),(-4,-3)]*3,12)
    total+=trial([(1,-6),(-2,3),(-1,6),(2,-3)]*3,6)
    total+=trial([(0,1),(-1,0),(0,0),(1,0)]*3,1)
    print(total,'kernel entries and',4*12*60,'zero boundaries passed')
