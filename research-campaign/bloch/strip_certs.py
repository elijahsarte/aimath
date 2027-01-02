"""Exact first variations for single lifted strips via Schwarzian recurrences."""
from math import isqrt,comb
from fractions import Fraction as Q

S=10**65
N=102
class B:
    """Enclose (x+i sqrt(3) y)/S with Euclidean radius e/S."""
    __slots__=('x','y','e','upper')
    def __init__(self,x,y=0,e=0):
        self.x=x;self.y=y;self.e=e
        self.upper=isqrt(x*x+3*y*y)+1+e
    def __neg__(self):
        return B(-self.x,-self.y,self.e)
    def cc(self):
        return B(self.x,-self.y,self.e)
    def __add__(self,t):
        if t==0: return self
        return B(self.x+t.x,self.y+t.y,self.e+t.e)
    __radd__=__add__
    def __sub__(self,t):
        return self+-t
    def __mul__(self,t):
        if isinstance(t,int):
            return B(self.x*t,self.y*t,self.e*abs(t))
        return B((self.x*t.x-3*self.y*t.y)//S,(self.x*t.y+self.y*t.x)//S,
                 3+(self.upper*t.e+self.e*t.upper)//S)
    def __truediv__(self,d):
        assert isinstance(d,int) and d>0
        return B(self.x//d,self.y//d,3+self.e//d)
    def inv(self):
        r=self.x*self.x+3*self.y*self.y
        l=isqrt(r)
        assert l>self.e
        return B(S*S*self.x//r,-S*S*self.y//r,3+S*S*self.e//(l*(l-self.e)))
    def imag(self):
        return B(3*self.y,0,2*self.e) # sqrt(3) Im z
    def lo(self):
        return Q(self.x-self.e,S)
    def hi(self):
        return Q(self.x+self.e,S)

def box(a,b):
    assert a<=b
    x=int(S*(a+b)/2)
    return B(x,0,2+int(S*(b-a)/2))

def sqrt(x):
    r=isqrt(x.numerator*S*S//x.denominator)
    return B(r,0,1)

zero=B(0)
one=B(S)
n=[one,B(-S//2,S//2),B(-S//2,-S//2)]
k=(one*5+sqrt(Q(3))*3)/2
C=box(sqrt(k.lo()).lo(),sqrt(k.hi()).hi())
# The source central scale is the canonical AG expression.
alpha=box(Q('.47186165345'),Q('.47186165346'))

def coeff():
    L=100
    I=sum(Q(comb(2*j,j),8**j)*sum((-1)**a*comb(j,a)*(Q(1,3*a+1)+Q(2,6*a+1))
             for a in range(j+1)) for j in range(L))
    y=[zero,-box(I**3/16,(I+Q(6,2**L))**3/16)*sqrt(Q(2))]
    # B = (I/sqrt(2))^3/4 = I^3 sqrt(2)/16
    for i in range(N-2):
        y.append(sum(y[j]*y[i-j] for j in range(i+1))*6/((i+1)*(i+2)))
    def sol(a,b):
        g=[a,b]
        for i in range(N-2):
            g.append(-sum(y[j]*g[i-j] for j in range(i+1))*3/(16*(i+1)*(i+2)))
        return g
    X,Y=sol(zero,one),sol(one,zero)
    vals=[]
    for g in (X,Y):
        v=sum(t/2**j for j,t in enumerate(g))
        e=Q(4)*Q(5,8)**N/(1-Q(5,8))
        vals.append(box(v.lo()-e,v.hi()+e))
    mid=C-box(sqrt(k.lo()-1).lo(),sqrt(k.hi()-1).hi())
    A=mid*vals[1]*vals[0].inv()
    assert alpha.lo()<A.lo()<=A.hi()<alpha.hi()
    assert A.hi()<Q(".471861653452682")
    return [a*alpha for a in X],Y

P,D=coeff()
def conv(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(N)]

PP,PD,DD=conv(P,P),conv(P,D),conv(D,D)
def raw_tile(z,i,j,odd):
    u=z*z.cc()
    assert u.lo()>Q('.65')**2 and u.hi()<1
    V=[(one+u)*b-z*c-z.cc()*a for a,b,c in zip(PP,PD,DD)]
    D=conv(V,V)
    f=D[0].inv()
    g=[f]
    while len(g)<N:
        r=len(g)
        m=min(2*r,N)
        high=[-sum(g[k]*D[l-k] for k in range(r)) for l in range(r,m)]
        g.extend([sum(g[k]*high[j-k] for k in range(j+1)) for j in range(m-r)])
    a,b=n[i]/2,n[j]/2
    J=sum(t*(n[(l+1)*j%3]-n[(l+1)*i%3])/((l+1)*2**(l+1)) for l,t in enumerate(g))
    E=(b-a)*J
    return (E.cc() if odd else E)*alpha*alpha*(one-u)*(one-u)

def tile(z,i,j,odd):
    return raw_tile(z,i,j,odd).imag()

def step(T,i):
    z,s,o=T;m=n[i]
    return (C*m*z.cc()-one)*(z.cc()-C*m.cc()).inv(),(s+2*i*(-1)**o)%3,1-o

def ctr(T):
    z,s,o=T
    return ((1-s*(-1)**o)%3,(-1-s*(-1)**o)%3)

def strip(path,L=14):
    T=zero,0,0
    for i in path:T=step(T,i)
    result=tile(T[0],*reversed(ctr(T)),T[2])
    tail=Q(0)
    for a in (0,1):
        V=T
        for l in range(L):
            V=step(V,ctr(V)[a])
            result+=tile(V[0],*reversed(ctr(V)),V[2])
        w=V[0]*n[ctr(V)[a]].cc()
        if a==1:w=w.cc()
        center=B(-73*S//100,39*S//100)
        assert (w-center).upper<S//20
        assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper<S//40
        assert 2*(k.hi()-1)<(C.lo()+Q('.68'))**2
        tail+=Q(200)*(1-(w*w.cc()).lo())**2
    error=tail+(2*L+1)*Q(660)*Q(50,69)**N/(1-Q(50,69))
    print(float(result.lo()),float(result.hi()))
    assert result.hi()<0
    low=-result.hi()/Q('6.28320')-error
    print(path,float(low),float(error),float(result.hi()-result.lo()))
    return low
if __name__=='__main__':
    from shells import geometry,AG,remainder,product
    assert __debug__
    R=Q('.69')
    h=R*(alpha.hi()+R**3)/(1+alpha.hi()*R**3)
    assert h<Q('.5') and 1/(1-R**2)<Q('1.91')
    assert (Q('1.91')/Q('.075'))**2<660
    assert Q(3,2)*Q(1,6)*660*Q(4,3)<230
    assert Q(3,2)*Q('.87')*Q(1,6)*660*Q(4,3)<200
    a,b=Q('.00031807'),Q('.00013914')
    assert strip([1,2])>a and strip([2,0,2])>b
    t=Q('.000644')
    v,u,shape=Q('1.5009'),Q('3.00001'),Q('1.125002')
    print(geometry(t,u,shape))
    for s in product(range(-1,2),repeat=3):
        active=sum(x!=0 for x in s)
        if active<3:remainder(s,t,Q(1) if active<2 else v)
    err=Q('1.05306196')-Q('.05128970')+v-Q('1.500603218')+u-Q('3.000000728')
    gain=6*(a+b)*t-(err+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert AG/(1+gain)<Q('.471861236100')
