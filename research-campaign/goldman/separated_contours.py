"""OpenAI Codex. Exact two-contour estimates for the same cubic filter."""
from separated_weight import Q, factorial, triples, norm, positive, plus, scale, mul, weight, beta, r

rows=[(Q('.70'),Q('2.250'),Q('2.520'),Q(0),Q('.32')),
      (Q('.27'),Q('3.980'),Q('5.120'),Q('.32'),Q('.77'))]
extra=[(5329,112740,8928),(5444,114250,8706)]
power=Q(11,25)

def verify(i,n):
    a=Q(2*i+1,n)
    for j,(b,c,d) in enumerate(triples+extra):
        B=[1,Q(b,10000),Q(c,10**6),Q(d,10**6)]
        M=1-B[1]*r+B[2]*r*r-B[3]*r**3-Q(1,10000)
        assert M>Q(2,3) and sum(B)<2 and min(B)>=0
        assert sum(u*r**i for i,u in enumerate(B) if i)<1
        counts=[]
        for t,R,L,start,end in rows:
            f,s=norm(B,a,R+Q(1,n))
            k=positive(plus([L**8*M*M],scale(mul(f,s),-1)))
            if not k:break
            counts.append(k)
        else:
            g,_=norm(B,0,r)
            h=positive(plus(g,[-M*M]))
            if h:return j,*counts,h

def audit(p=10000,n=100):
    assert r*weight>1 and 100*(1-(r*weight)**(-2))>1 and weight/(weight-1)<3
    assert rows[0][3]==0 and rows[0][4]==rows[1][3] and rows[1][4]==power*Q(7,4)<1
    for t,R,L,start,end in rows:
        z=(R-1/t)**2
        assert R>1/t and sum(z**i/factorial(i) for i in range(9))>1/(1-t*t)
        assert ((R+2)/L)**3<8 and L**4>3
        for x in (start,end):
            N=100
            assert p%N==0 and N*power%1==0 and N*x%1==0
            v=(beta/4)**N*(weight*L)**int(N*power)*t**int(N*x)
            v*=(1+x)**int(N*(1+x))*(1-x)**int(N*(1-x))
            assert 1440**2*p**3*v**(2*(p//N))<1
            assert Q(p+1,p)**(3*N)*v**2<1
    checks=[verify(i,n) for i in range(n)]
    print('failures',[i for i,c in enumerate(checks) if not c])
    assert all(checks)
    print('cells, filters, leaves per circle',n,len({c[0] for c in checks}),
          [sum(c[k] for c in checks) for k in range(1,4)])

if __name__=='__main__':
    assert __debug__
    audit()
