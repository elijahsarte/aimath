"""Direction-dependent bounds for the reflected layer integrals."""
from shells import S,Q,geometry,AG,angular,reflect,remainder,product
from math import acosh,ceil,factorial

K=S(Q(5,2),Q(3,2))
DEN=10**7


def up(z):
    # Prove an outward rational enclosure of C*z, including negative z.
    y=Q(ceil(K.approx()**.5*z.approx()*DEN)+1,DEN)
    cmp=K*z*z
    if z.sign()>=0:
        assert y>=0 and cmp<=S(y*y)
    elif y<0:
        assert S(y*y)<=cmp
    return y


def lines(level):
    points=[]
    for seq in product(range(3),repeat=level):
        if any(a==b for a,b in zip(seq,seq[1:])):
            continue
        line=S(1),[S(int(i==seq[-1])) for i in range(3)]
        for i in reversed(seq[:-1]):
            line=reflect(line,i)
        p,h=line
        assert p.sign()>0
        points.append((up((3*h[0]-sum(h))/(2*p)),up(S(0,1)*(h[1]-h[2])/(2*p))))
    return points


def logup(x):
    if x<=1:
        return Q(0)
    y=ceil(acosh(float(x))*DEN)+1
    assert y>0
    # The even Taylor polynomial up to degree fourteen bounds cosh from below.
    poly=sum(y**(2*j)*DEN**(14-2*j)*(factorial(14)//factorial(2*j)) for j in range(8))
    assert poly*x.denominator>=x.numerator*DEN**14*factorial(14)
    return Q(y,DEN)


def layer(level,N):
    assert __debug__ and N>0 and level in (2,3,4)
    centers=lines(level)
    grid=[(int(x*DEN),int(y*DEN)) for x,y in centers]
    assert all(x*DEN==u and y*DEN==v for (x,y),(u,v) in zip(centers,grid))
    end=Q('.577351')
    assert 3*end*end>=1 and end<1
    step=end.numerator
    M=end.denominator*N
    m=M*M
    out=0
    scale=10**11
    for j in range(N):
        a=step*j
        b=a+step
        ca,cb=m-a*a,m-b*b
        sa,sb=2*M*a,2*M*b
        den=m+a*a
        num=max(x*(ca if x>=0 else cb)+y*(sb if y>=0 else sa) for x,y in grid)
        assert num>0
        angle=logup(Q(num,den*DEN))
        term=angle*m*scale/den
        out+=ceil(term)
    out=Q(out,scale)
    # The pi bound is independently replayed in angular(64).
    return 6*out*end/(N*Q('3.14159265'))


if __name__=="__main__":
    B=angular(64)
    s2,s3=layer(2,16384),layer(3,16384)
    k2,k3=Q('1.5005'),Q('3.000001')
    shape=Q('1.125001')
    total=B+(k2-1)*s2+(k3-k2)*s3
    print(float(s2),float(s3),float(total))
    t=Q(322,10**6)
    print(geometry(t,k3,shape))
    for s in product(range(-1,2),repeat=3):
        active=sum(x!=0 for x in s)
        if active<=1:
            remainder(s,t,Q(1))
        if active<=2:
            remainder(s,t,k2)
    gain=Q('.002022')*t-(total+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert s2<Q('.586047') and s3<Q('.349330')
    assert total<Q('2.017943') and gain>Q('.00000032521')
    assert AG/(1+gain)<Q('.4718615')
