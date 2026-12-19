"""OpenAI Codex. Decouple the degree and cubic power with a fixed pole budget."""
from separated_radial import Q, triples, norm, positive, plus, scale, mul, r, weight, beta
from separated_radial import rows as contours

L=tuple(map(Q,('2.285','2.408','2.592','3.333','6.444','21.49','132.6')))
cuts=(0,85,160,310,560,760,886,940)

def price():
    assert 0<r<1 and r*weight>1 and 256*(1-(r*weight)**(-2))>1
    assert weight/(weight-1)<4 and cuts[0]==0 and cuts[-1]==473+467
    assert all(i<j for i,j in zip(cuts,cuts[1:]))
    rate=Q(1997,2000)
    for i,((t,R,_,_,_),l) in enumerate(zip(contours,L,strict=True)):
        assert l**3>3 and 2*l>R+2
        fixed=(beta/4)**1000*weight**473*l**467*(R+2)**6
        for j in cuts[i:i+2]:
            s=Q(j,1000)
            assert fixed*t**j*(1+s)**(1000+j)*(1-s)**(1000-j)<rate**1000
    p=16000
    assert 3072**2*p**3*rate**(2*p)<1
    assert Q(p+1,p)**3*rate**2<1

def cell(i,n):
    a=Q(2*i+1,n)
    j=int(10*a)
    b,c,d=[round(x+(10*a-j)*(y-x)) for x,y in zip(triples[j],triples[j+1])]
    B=[1,Q(b,10**6),Q(c,10**6),Q(d,10**6)]
    M=1-B[1]*r+B[2]*r*r-B[3]*r**3-Q(1,10000)
    assert M>Q(2,3) and sum(B)<2 and min(B)>=0
    assert sum(u*r**i for i,u in enumerate(B) if i)<1
    counts=[]
    for (_,R,_,_,_),l in zip(contours,L,strict=True):
        radius=R+Q(1,n)
        f,_=norm(B,a,radius)
        y=[(a+radius)**2,-4*a*radius]
        k=positive(plus([l**6*M*M],scale(mul(f,mul(y,mul(y,y))),-1)))
        if not k:break
        counts.append(k)
    else:
        g,_=norm(B,0,r)
        h=positive(plus(g,[-M*M]))
        if h:return [counts+[h]]
    assert n<3200,(i,n)
    return cell(2*i,2*n)+cell(2*i+1,2*n)

if __name__=='__main__':
    assert __debug__
    price()
    checks=[v for i in range(200) for v in cell(i,200)]
    print('cells, leaves per circle',len(checks),list(map(sum,zip(*checks,strict=True))))
