"""Use the derivative reflection relation and the sign of its first free mode."""
from harmonic import Q,AG,up,saving
from shells import radius,S


def gain_bound():
    saving()
    radius(2,Q('.5'))
    radius(3,Q('.59'))
    r,q,R,h=Q('.233'),Q('.234'),Q('.59'),Q('.69')
    k0,k1=Q('5.098'),Q('5.099')
    assert (1+q*q)**2<4*k0*q*q
    assert Q('.49')**2*(k1-1)<1<Q('.5')**2*(k0-1)
    s=Q('.61')
    for _ in range(4):
        M=4*Q('5.2')*s*s/(Q('3.14')*Q('.5')**2)
        x=(2*q)**6
        s=q*(1+up((M-1)*x/(4*(1-x))))
    assert s<Q('.244')
    M=10*Q('5.2')*s*s/(Q('3.14')*R*R)
    assert M<Q('2.82')
    x=(q/R)**6
    # degree j -> j+3 multiplies (j+1)j² by at most 4.
    assert 4*x<1
    assert (M-1)*7*36*x**2/(q*q*(1-4*x)) < Q('.49')**2
    u=3*k1/(1+k0+k0*k0)
    alpha=(k0-1)**2/(2*Q('2.259')*(1+k1+k1*k1))
    beta=1/u-u
    # Positive cosine bounds for the degree-three terms.
    # d=1/zeta=(1-k*nbar)/(C*n*(1-n)), n=exp(2pi i/3).
    # Encode p+q*n in pairs over Q(sqrt(3)), with n²=-1-n.
    k=S(Q(5,2),Q(3,2))
    def mul(z,w):
        a,b=z
        c,d=w
        return a*c-b*d,a*d+b*c-b*d
    def re(z):
        return z[0]-z[1]/2
    n=(S(0),S(1))
    z=k-1,-(k+2)
    assert S(k0)<k<S(k1)
    z2=mul(z,z)
    z4=mul(z2,z2)
    assert S(0)<re(mul(n,z4))
    assert S(3*(3*Q('2.259'))**5)<re(mul(mul(n,n),mul(z4,z)))
    assert 3*h*h*(1-u**3)>r*r/h**5

    f2=(M-1)*(r/R)**6
    f6=(M-1)*(r/R)**12
    def err(j):
        return up(f6*(r/h)**(2*j)/(h*h*(j+1)*(1-(r/h)**2)))
    m=alpha-err(6)
    l=beta*r/2-err(5)-err(7)
    assert min(m,l)>0
    loss=3*r*r*(m*m/(1+f2)+l*l/(1+2*f2))
    print('new',float(s),float(M),float(m),float(l),float(loss))
    assert loss>Q(".007896")
    return loss


if __name__=='__main__':
    loss=gain_bound()
    t=Q('.00046417')
    gain=Q('.002022')*t-(Q('1.05306196')-loss+Q(9,8))*t*t
    print(float(AG/(1+gain)))
    assert AG/(1+gain)<Q(".471861431215")
