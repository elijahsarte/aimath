"""OpenAI Codex. Certify seven contours at ratio 47/100."""
from separated_weight import Q, factorial, norm, positive, plus, scale, mul

weight,beta,r=Q('1.44'),Q('2.25'),Q('.696')
rows=[(Q('.99'),Q('2.021'),Q('2.31'),Q(0),Q('.1')),
      (Q('.74'),Q('2.189'),Q('2.44'),Q('.1'),Q('.22')),
      (Q('.56'),Q('2.400'),Q('2.745'),Q('.22'),Q('.38')),
      (Q('.38'),Q('3.027'),Q('3.565'),Q('.38'),Q('.6')),
      (Q('.22'),Q('4.769'),Q('6.72'),Q('.6'),Q('.77')),
      (Q('.105'),Q('9.630'),Q('22'),Q('.77'),Q('.88')),
      (Q('.04'),Q('25.041'),Q('134'),Q('.88'),Q('.94'))]
power=Q(47,100)
triples=[
    (0, 0, 0),
    (62334, 2554, 75),
    (121444, 8830, 348),
    (167818, 14651, 491),
    (212870, 23466, 1220),
    (254066, 29933, 992),
    (282215, 35769, 1623),
    (318000, 42767, 1404),
    (346642, 50869, 2265),
    (373776, 59092, 3116),
    (384709, 62232, 3656),
    (409594, 67799, 3518),
    (416441, 70806, 4258),
    (431999, 75302, 4584),
    (447311, 79879, 4934),
    (461263, 83275, 5019),
    (470535, 85585, 5142),
    (478990, 87770, 5286),
    (488571, 90112, 5390),
    (488141, 90582, 5656),
    (493762, 92207, 5813),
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
    assert len(triples)==21
    assert r*weight>1 and 256*(1-(r*weight)**(-2))>1 and weight/(weight-1)<4
    assert rows[0][3]==0 and rows[-1][4]==power*2<1
    assert all(a[-1]==b[-2] for a,b in zip(rows,rows[1:]))
    for t,R,L,start,end in rows:
        z=(R-1/t)**2
        if t==Q('.99'):
            assert 2/t<R
        elif t==Q('.74'):
            v,l=Q('.96'),Q('.25')
            tail=v**602/(301*(1-v*v))
            bound=sum((t**j-l*v**j)**2/j for j in range(1,301))+tail
            assert 0<l<1 and 0<t<v<1 and 1/t+l/v<R
            assert bound<(R-1/t-l/v)**2
        else:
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
    print('cells, leaves per circle',len(checks),[sum(c[k] for c in checks) for k in range(1,9)])

if __name__=='__main__':
    assert __debug__
    audit()
