"""OpenAI Codex. Exact univariate Bernstein tests for cubic contact filters."""
from fractions import Fraction as Q
from math import comb, factorial

def mul(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):out[i+j]+=x*y
    return out

def plus(f,g):
    out=list(f)+[0]*max(0,len(g)-len(f))
    for j,y in enumerate(g):out[j]+=y
    return out

def scale(f,v):
    return [x*v for x in f]

def positive(f,depth=12):
    n=len(f)-1
    b=[sum(f[i]*Q(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]
    def split(b,d):
        if min(b)>0:return 1
        if b[0]<=0 or b[-1]<=0 or d==0:return 0
        l,r=[b[0]],[b[-1]]
        while len(b)>1:
            b=[(x+y)/2 for x,y in zip(b,b[1:])]
            l.append(b[0]);r.append(b[-1])
        x=split(l,d-1)
        if not x:return 0
        y=split(r[::-1],d-1)
        return x+y if y else 0
    return split(b,depth)

def norm(B,a,r):
    # w = -a + r exp(i theta), u=(1+cos theta)/2
    y=[(a+r)**2,-4*a*r]
    z=[-2*(a+r),4*r]
    powers=[[2],z]
    for i in range(2,4):
        powers.append(plus(mul(z,powers[-1]),scale(mul(y,powers[-2]),-1)))
    f=[];s=[1]
    for j,b in enumerate(B):
        f=plus(f,scale(s,b*b))
        for i in range(j+1,len(B)):
            f=plus(f,scale(mul(s,powers[i-j]),b*B[i]))
        s=mul(s,y)
    return f,s

triples=[
    (0,0,0),(900,5750,213),(1800,23000,1700),(2975,54050,5969),
    (3750,76000,7700),(4600,100200,9588),
    (4950,108750,9875),(4955,103880,8775),(5008,102700,8150),(5050,101750,7769)]
L=Q(28,5)
def verify(i,n):
    a=Q(2*i+1,n)
    R=Q(133,50)+Q(1,n)
    for j,(b,c,d) in enumerate(triples):
        B=[1,Q(b,10000),Q(c,10**6),Q(d,10**6)]
        r=Q(51,100)
        M=1-B[1]*r+B[2]*r*r-B[3]*r**3-Q(1,10000)
        assert M>Q(7,10) and sum(B)<2 and min(B)>=0
        assert sum(u*r**i for i,u in enumerate(B) if i)<1
        f,s=norm(B,a,R)
        k=positive(plus([L**8*M*M],scale(mul(f,s),-256)))
        if not k:continue
        g,_=norm(B,0,r)
        h=positive(plus(g,[-M*M]))
        if h:return j,k,h
    return None

def test(n=100):
    t=Q(461,1000)
    assert t**7*Q(17,10)**17*Q(3,10)**3<1
    z=(Q(133,50)-1/t)**2
    assert sum(z**i/factorial(i) for i in range(6))>1/(1-t*t)
    assert Q(133,50)>1/t and 2+Q(133,50)<5
    assert 36*(1-Q(50,51)**2)>1
    assert (10/L)**3<6 and (20*2**4)<7*L**4
    assert 432*3550*L**1420<2**3550
    assert Q(3551,3550)**5*L**2<2**5
    for p in range(10,1010):
        q,m=2*p//5,p//10
        assert 0<=q-4*m<=3 and 10*(q+3*m)<=7*p
    for B in triples:
        a,r=Q(3,2),Q(19,7)
        B=[1,Q(B[0],10000),Q(B[1],10**6),Q(B[2],10**6)]
        f,s=norm(B,a,r)
        for u in (0,1):
            w=-a+r*(2*u-1)
            assert sum(c*u**i for i,c in enumerate(f))==sum(c*w**i for i,c in enumerate(B))**2
            assert sum(c*u**i for i,c in enumerate(s))==w**8
    checks=[verify(i,n) for i in range(n)]
    assert n==100
    assert all(checks)
    print('cells, filters used, Bernstein leaves',n,len({c[0] for c in checks}),sum(c[1]+c[2] for c in checks))

if __name__=='__main__':
    assert __debug__
    test()
