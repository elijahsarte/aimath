"""OpenAI Codex. Signed Abel kernels and exact row budgets."""
from fractions import Fraction as Q
from math import comb,factorial
from functools import cache
from saturated_split import lower

u=Q(1,10)
r=Q(9995,10000)
v=Q(101,1000)
M=Q(33,8)
rho=Q(32,1000)
cut=14

def size(w,start=2,phase=False,u=u):
    assert 2*(Q(9,7)*w)**2<1
    return sum(((l-(l-1)*u)*w**(l-1)*(l-1 if phase else 1))**2/(2*l-1)
               for l in range(start,8))+Q(128,15)*w**14*(49 if phase else 1)

def direct():
    R=Q(974,1000)
    m=Q(944,1000)
    b=Q(12,100)
    w=u/m
    assert size(u)<(1-R)/(1+R)
    assert size(w)<b*b and b*b*(1-R*R)<(R-m)**2
    assert Q(101,100)**2*(1-b*b*(1-R*R)/m**2)>1
    assert size(w,phase=True)<Q(125,1000)**2
    phase=Q(125,1000)*Q(101,100)*b/m
    assert (Q(19,2)-1-R*R)/(4*R*R)<2
    # Same lower bound as saturated_split at the new cutoff.
    assert lower(R)<Q(38,10) and 1+R*R-Q(16,100)>Q(178,100)
    assert 4*R*R>Q(379,100)
    beta=Q(455,100)
    a=-beta/8*Q(379,100)**2
    c=Q(98,10)-beta/8*Q(178,100)**2
    d=18-beta/4*Q(379,100)*Q(178,100)
    assert c-d*d/(4*a)<Q(126,10)*R**3
    t=Q(155,100)
    assert a*t*t+d*t+c<6*R**3 and 2*a*t+d<0
    t=Q(181,100)
    assert a*t*t+d*t+c<0 and 2*a*t+d<0
    gap=Q(54,1000)
    assert size(w,4)<gap**2*(1-r*r)
    loss=max((2-u)*w*t+(3-2*u)*w*w,(2-u)*w*Q(155,100)+Q(21,10)*(3-2*u)*w*w,(2-u)*w*2)+gap+phase
    assert 2*loss+b*b<1
    print('direct loss',float(loss))
    return phase,b

def bounds():
    assert (1-r*r)<rho**2 and u/(r-Q(12,100)*rho)<v
    a=Q(9,10)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    assert (Q(19,2)-1-r*r)/(4*r*r)*2*v<Q(39,100)
    assert Q(73,100)**2>Q(52,100)
    for d in range(4):
        l=cut+1
        e=Q(3,4)*l*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        assert Q(l+1,l)*2*v*Q(l+d+1,l-d)<Q(1,2)
        assert 2*e<Q(1,5000)

def bern(p,M=M):
    n=len(p)-1
    return [sum(p[j]*M**j*Q(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]

@cache
def coeff(a,i,j):
    l=a-1
    d=j-i
    if d>l:return 0,0
    t=a*(i+j-1)*comb(2*l,l+d)-2*a*i*j*sum(Q(comb(l,h)*comb(l,h-d),i+h) for h in range(d,l+1))
    h=-l*sum((a-2*k)*comb(a,k)*comb(a-2,k-i-j) for k in range(i+j,a+1))
    return t,h

def rows(k,v=v,M=M,cap=Q(37,100),bound=Q(48,100),negative=Q(116,1000),n=55,limits=(Q(20,100),Q(10,100),Q(10,100))):
    w=[0]+[sum((-1)**a*comb(j+a-2,2*a-2)*j*v**(j-1)/2/a for j in range(max(2,a),k+1)) for a in range(1,k+1)]
    p=[0]+[w[a]*a for a in range(2,k+1)]
    for limit in (cap,*limits):
        assert max(map(abs,bern(p,M)),default=0)<=limit
        p=[j*p[j] for j in range(1,len(p))]
    assert w[1]<=-negative
    total=sum(abs(w[a])*a*a*4**(a-1) for a in range(2,k+1))
    assert cap+total<=(bound-cap)*(2*n-1)
    mat=[0]*(n+k)
    for i in range(1,n):
        for j in range(i,i+k):
            z,b=[sum(w[a]*coeff(a,i,j)[t] for a in range(2,k+1)) for t in range(2)]
            if i==j:
                mat[i]+=z+abs(b)+2*cap*i
            else:
                add=abs(z)+abs(b)
                mat[i]+=add*(20 if i==1 else 1)
                mat[j]+=add*(Q(1,20) if i==1 else 1)
    assert mat[1]<3 and all(mat[i]<(2*i-1)*bound for i in range(2,n))
    return max(mat[i]/(2*i-1) for i in range(2,n))


def nonlinear():
    A=Q(204,100)
    assert A*A>M
    # Hardy and planar bounds in units of sqrt(delta).
    h,j,d,t=Q(59,100),Q(34,100),Q(83,100),Q(42,100)
    eta=Q(16,1000)
    assert eta**2>(1-r)/(1+r)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    # Convolution constants decrease from n=6 onward.
    def weight(n):return sum(Q(1,2*i-1) for i in range(2,n-1))/(n-1)
    assert max(map(weight,range(4,7)))<Q(39,100)**2
    assert Q(39,100)+2*eta*h+eta**2<t
    B1,B2,B3=Q(2,10),Q(1,10),Q(1,10)
    error=rho*t*((12*A*B1+8*A**3*B2)*h/6+(12*A*B2+8*A**3*B3)*j/3+
                 2*(2*B1+4*M*B2)*d)
    # Bound all omitted column transforms including the first monomial.
    eps=Q(1,5000)
    remainder=eps*(1+(1+2*M)*h*h+2*(d*d+4*A*j*d+(1+2*M)*j*j))
    loss=Q(48,100)-Q(116,1000)+3*eta**2+error+remainder
    print('nonlinear, omitted, kernel',*(float(x) for x in (error,remainder,loss)))
    return loss

if __name__=='__main__':
    assert __debug__
    phase,b=direct()
    bounds()
    print('maximum low row',max(float(rows(k)) for k in range(3,cut+1)))
    loss=nonlinear()
    assert 2*(loss+phase)+b*b<1
    print('margin',float(1-2*(loss+phase)-b*b))
