"""OpenAI Codex. Certify four contours at ratio 93/200."""
from separated_weight import Q, factorial, norm, positive, plus, scale, mul

weight,beta,r=Q('1.44'),Q('2.25'),Q('.696')
rows=[(Q('.74'),Q('2.242'),Q('2.389'),Q(0),Q('.28')),
      (Q('.40'),Q('2.918'),Q('3.46'),Q('.28'),Q('.58')),
      (Q('.25'),Q('4.255'),Q('5.60'),Q('.58'),Q('.765')),
      (Q('.08'),Q('12.581'),Q('36.2'),Q('.765'),Q('.93'))]
power=Q(93,200)
triples=[
    (0, 0, 0),
    (59605, 2356, 72),
    (119322, 9286, 501),
    (180721, 21368, 1738),
    (222509, 28026, 1842),
    (258614, 34525, 1929),
    (290112, 41963, 2619),
    (320844, 50647, 3601),
    (354536, 60539, 4440),
    (376931, 65978, 4665),
    (387503, 68684, 5021),
    (408519, 73506, 5032),
    (419760, 76638, 5350),
    (427581, 79330, 5764),
    (442250, 83182, 5953),
    (452201, 86331, 6278),
    (464575, 89949, 6541),
    (469787, 92343, 6993),
    (479237, 95335, 7284),
    (487145, 97635, 7479),
    (497166, 100141, 7521),
]
def verify(i,n):
    a=Q(2*i+1,n)
    j=min(19,int(10*a))
    b,c,d=[round(x+(10*a-j)*(y-x)) for x,y in zip(triples[j],triples[j+1])]
    B=[1,Q(b,10**6),Q(c,10**6),Q(d,10**6)]
    M=1-B[1]*r+B[2]*r*r-B[3]*r**3-Q(1,10000)
    assert M>Q(2,3) and sum(B)<2 and min(B)>=0
    assert sum(u*r**i for i,u in enumerate(B) if i)<1
    counts=[]
    for t,R,L,start,end in rows:
        f,_=norm(B,a,R+Q(1,n))
        y=[(a+R+Q(1,n))**2,-4*a*(R+Q(1,n))]
        k=positive(plus([L**6*M*M],scale(mul(f,mul(y,mul(y,y))),-1)))
        if not k:break
        counts.append(k)
    else:
        g,_=norm(B,0,r)
        h=positive(plus(g,[-M*M]))
        if h:return j,*counts,h

def audit(p=34000,n=100):
    assert r*weight>1 and 256*(1-(r*weight)**(-2))>1 and weight/(weight-1)<4
    assert rows[0][3]==0 and rows[-1][4]==power*2<1
    assert all(a[-1]==b[-2] for a,b in zip(rows,rows[1:]))
    for t,R,L,start,end in rows:
        z=(R-1/t)**2
        assert R>1/t and sum(z**i/factorial(i) for i in range(9))>1/(1-t*t)
        assert max(1,(R+2)/L)**2<4 and L**3>3
        for x in (start,end):
            N=200
            assert p%N==0 and N*power%1==0 and N*x%1==0
            v=(beta/4)**N*(weight*L)**int(N*power)*t**int(N*x)
            v*=(1+x)**int(N*(1+x))*(1-x)**int(N*(1-x))
            assert 1536**2*p**3*v**(2*(p//N))<1
            assert Q(p+1,p)**(3*N)*v**2<1
    def part(i,n):
        result=verify(i,n)
        if result:return [result]
        assert n<1600,(i,n)
        return part(2*i,2*n)+part(2*i+1,2*n)
    checks=[v for i in range(n) for v in part(i,n)]
    print('cells, leaves per circle',len(checks),[sum(c[k] for c in checks) for k in range(1,6)])

if __name__=='__main__':
    assert __debug__
    audit()
