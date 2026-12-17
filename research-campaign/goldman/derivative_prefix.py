"""OpenAI Codex. Exact checks for the sharp logarithmic derivative prefix test."""
from fractions import Fraction as Q
from math import comb, factorial


def cap(p, j):
    return 2*p+1-(-1)**j


def diagonal(p, t):
    return comb(2*p+t-1,t)


def w(p, k):
    return Q(k*(2*p+1)*comb(2*p,p-k), p*((p+1)**2-k*k))


def goodman(p,k,n):
    return Q(2*k*factorial(n+p),
             (n*n-k*k)*factorial(n-p-1)*factorial(p+k)*factorial(p-k))


def scalar():
    checks = 0
    for p in range(1,41):
        A = [(p+t)*diagonal(p,t) for t in range(41)]
        for t in range(1,41):
            assert t*A[t] == sum(cap(p,j)*A[t-j] for j in range(1,t+1))
            for k in range(1,p+1):
                W = w(p,k)
                s = p-k
                assert diagonal(p,t)*W <= goodman(p,k,p+t)
                assert k/W <= p
                assert k*sum(cap(p,j) for j in range(t,t+s+1)) <= W*p*cap(p,t)
                checks += 1
    return checks


def extremes():
    # At a vertex of the prefix polytope a nonzero entry exhausts the budget.
    count = 0
    for p in range(1,6):
        for t in range(1,11-p):
            A = [(p+i)*diagonal(p,i) for i in range(t+1)]
            for k in range(1,p+1):
                length = t+p-k
                for mask in range(1<<length):
                    left = value = 0
                    for j in range(1,length+1):
                        left += cap(p,j)
                        if mask>>(j-1)&1:
                            if j<t:
                                value += left*A[t-j]*w(p,k)
                            if j==length:
                                value += left*k
                            left = 0
                    assert value <= t*A[t]*w(p,k)
                    count += 1
    return count


def example(p,q,poles,order):
    # F' = z^(q-1) prod (1-a*z)^(-alpha) (1+rho*a*z)^beta.
    assert all(0 <= beta <= alpha and abs(a)<=1 and 0<=rho<=1
               for a,alpha,beta,rho in poles)
    assert sum(alpha+beta*rho*(1-rho)/2 for a,alpha,beta,rho in poles) <= 2*p+1
    assert sum(beta*rho for a,alpha,beta,rho in poles) <= 1
    b = [sum(a**j*(alpha-beta*(-rho)**j) for a,alpha,beta,rho in poles)
         for j in range(order+1)]
    c = [Q(0)]*q+[Q(1,q)]
    for n in range(q+1,order+1):
        j = n-q
        assert sum(abs(x) for x in b[1:j+1]) <= (2*p+1)*j+j%2
        c.append(sum(k*c[k]*b[n-k] for k in range(q,n))/(n*(n-q)))
    baseline = sum(w(p,k)*abs(c[k]) for k in range(1,p+1))
    assert all(abs(c[n])<=diagonal(p,n-p)*baseline for n in range(p+1,order+1))
    return c


def examples():
    rows = 0
    for p in range(1,11):
        D = 2*p+1
        for q in range(1,p+1):
            for poles in [[(Q(1),Q(D),Q(1),Q(1))],
                          [(Q(1),Q(D)-Q(1,8),Q(1),Q(1,2))],
                          [(Q(-1),Q(1,2),Q(1,3),Q(1)),(Q(1),Q(D)-Q(1,2),Q(2,3),Q(1))],
                          [(Q(1),Q(D-1),Q(1,2),Q(1,2)),(Q(-1,2),Q(1,3),Q(1,5),Q(2,3)),
                           (Q(2,3),Q(1,2),Q(1,3),Q(1,4))]]:
                c = example(p,q,poles,p+20)
                if q==p and poles[0][1]==D:
                    assert all(c[p+t]*p == diagonal(p,t) for t in range(21))
                rows += 20
    return rows


if __name__=='__main__':
    assert __debug__
    print('scalar, prefix vertices, derivative examples',scalar(),extremes(),examples())
