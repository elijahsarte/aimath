"""OpenAI Codex. Tilt the binomial costs and certify cubic filter norms."""
from separated_cubic import Q, factorial, triples, norm, positive, plus, scale, mul

u=Q(17,20)
weight=u*(1+u)
beta=(1+u)/u
r=Q(16,25)
def verify(i,n,R,L):
    a=Q(2*i+1,n)
    for j,(b,c,d) in enumerate(triples):
        B=[1,Q(b,10000),Q(c,10**6),Q(d,10**6)]
        M=1-B[1]*r+B[2]*r*r-B[3]*r**3-Q(1,10000)
        assert M>Q(7,10) and sum(B)<2 and min(B)>=0
        assert sum(u*r**i for i,u in enumerate(B) if i)<1
        f,s=norm(B,a,R+Q(1,n))
        k=positive(plus([L**8*M*M],scale(mul(f,s),-1)))
        if not k:continue
        g,_=norm(B,0,r)
        h=positive(plus(g,[-M*M]))
        if h:return j,k,h
    return None

def test(n,R,L):
    checks=[verify(i,n,R,L) for i in range(n)]
    print('failures', [i for i,c in enumerate(checks) if not c])
    assert all(checks)
    print('cells, filters used, Bernstein leaves',n,len({c[0] for c in checks}),sum(c[1]+c[2] for c in checks))

def range_check(a,b,t,R,L,start):
    s=Q(7*a,4*b)
    d,e=s.numerator,s.denominator
    assert t**d*(1+s)**(e+d)*(1-s)**(e-d)<1
    z=(R-1/t)**2
    assert R>1/t and 2+R<5
    assert sum(z**i/factorial(i) for i in range(6))>1/(1-t*t)
    assert r*weight>1 and 100*(1-(r*weight)**(-2))>1
    assert weight/(weight-1)<3 and L>1 and (5/L)**3<6 and L**4>Q(20,7)
    assert 0<a<b and 0<s<1 and beta<=start
    assert start%b==0
    assert 1080**2*start**3*(beta/4)**(2*start)*(L*weight)**(2*a*(start//b))<1
    assert Q(start+1,start)**(3*b)*(beta/4)**(2*b)*(L*weight)**(2*a)<1
    test(100,R,L)

if __name__=='__main__':
    assert __debug__
    range_check(2,5,Q(461,1000),Q(266,100),Q(283,100),1600)
    range_check(81,200,Q(456,1000),Q(2677,1000),Q(2848,1000),16000)
