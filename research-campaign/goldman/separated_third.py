"""OpenAI Codex. Certify three contours at ratio 23/50."""
from separated_weight import Q, factorial, norm, positive, plus, scale, mul, weight, beta, r

rows=[(Q('.70'),Q('2.250'),Q('2.38'),Q(0),Q('.32')),
      (Q('.30'),Q('3.641'),Q('4.36'),Q('.32'),Q('.70')),
      (Q('.10'),Q('10.101'),Q('24.2'),Q('.70'),Q('.92'))]
power=Q(23,50)
triples=[
    (0, 0, 0),
    (58843, 2314, 71),
    (112861, 7133, 116),
    (150304, 10435, 92),
    (187915, 15330, 67),
    (225666, 21769, 164),
    (260792, 29583, 710),
    (292463, 39632, 2155),
    (325653, 48521, 2824),
    (355421, 58700, 4124),
    (383656, 67781, 5052),
    (405262, 73715, 5363),
    (417704, 77553, 5800),
    (432887, 81918, 6114),
    (445896, 86041, 6524),
    (457663, 89869, 6928),
    (474560, 94842, 7210),
    (482738, 98016, 7711),
    (493902, 101190, 7877),
    (499897, 103375, 8281),
    (507013, 105232, 8374),
]

for i in range(10,15):
    triples.append(tuple((a+b)//2 for a,b in zip(triples[i],triples[i+1])))

def verify(i,n):
    a=Q(2*i+1,n)
    for j in sorted(range(len(triples)),key=lambda j:abs(j-10*a)):
        b,c,d=triples[j]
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

def audit(p=18000,n=100):
    assert r*weight>1 and 100*(1-(r*weight)**(-2))>1 and weight/(weight-1)<3
    assert rows[0][3]==0 and rows[-1][4]==power*2<1
    assert all(a[-1]==b[-2] for a,b in zip(rows,rows[1:]))
    for t,R,L,start,end in rows:
        z=(R-1/t)**2
        assert R>1/t and sum(z**i/factorial(i) for i in range(9))>1/(1-t*t)
        assert max(1,(R+2)/L)**2<4 and L**3>3
        for x in (start,end):
            N=100
            assert p%N==0 and N*power%1==0 and N*x%1==0
            v=(beta/4)**N*(weight*L)**int(N*power)*t**int(N*x)
            v*=(1+x)**int(N*(1+x))*(1-x)**int(N*(1-x))
            assert 720**2*p**3*v**(2*(p//N))<1
            assert Q(p+1,p)**(3*N)*v**2<1
    checks=[verify(i,n) for i in range(n)]
    print('failures',[i for i,c in enumerate(checks) if not c])
    assert all(checks)
    print('cells, filters, leaves per circle',n,len({c[0] for c in checks}),
          [sum(c[k] for c in checks) for k in range(1,5)])

if __name__=='__main__':
    assert __debug__
    audit()
