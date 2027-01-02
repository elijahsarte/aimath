"""Rational Cauchy coverage for order p with a gap of at least two."""
from math import comb, isqrt

SCALE=10**18

def ceildiv(n,d):
    return (n+d-1)//d

def bound(a,b,c,d):
    """Enclose L for radius a/b, parameter c/d."""
    assert 0<a<b and 0<c<4*d
    n=ceildiv(10*b,b-a)
    x=SCALE
    y=0
    for i in range(1,n+2):
        x=ceildiv(x*a*a,b*b)
        if 2<=i<=n:
            y+=ceildiv(x*c,2*i*d-c)
    y+=ceildiv(x*c*b*b,(2*(n+1)*d-c)*(b*b-a*a))
    L=isqrt(y*SCALE)+1
    assert 0<L<SCALE
    return L

def power_floor(a,b,j,t):
    m=a*t//b
    x=t
    while j:
        if j%2:
            x=x*m//t
        j//=2
        m=m*m//t
    return x

def growth(L,c,d):
    # Enclose (1-L/SCALE)^(-2d/c) * SCALE from above.
    bot=0
    top=SCALE
    N=SCALE**(c+2*d)
    B=(SCALE-L)**(2*d)
    while top**c*B<N:
        top*=2
    while top-bot>1:
        mid=(top+bot)//2
        if mid**c*B>=N:
            top=mid
        else:
            bot=mid
    return top

def test(p,j,a,b,c,d,E):
    # Prove ((a/b)^j * binom(2p+j-1,j))^c (1-L/SCALE)^(2pd) > 1.
    t=10**(ceildiv(2*j*(b-a),b)+40)
    m=power_floor(a,b,j,t)
    assert m>0
    n=comb(2*p+j-1,j)
    assert m*n*SCALE**p>t*E**p, (p,j,a,b,c,d)

BASE=[
    (3,12,7,10,1,1),
    (12,22,4,5,1,1),
    (22,44,9,10,2,3),
    (44,56,936,1000,3,5),
]

CONES=[
    (3,1,4,3,5,3,2),
    (3,4,15,4,5,1,1),
    (3,15,60,19,20,1,2),
    (3,60,100,39,40,1,2),
    (4,100,150,49,50,1,2),
    (5,150,290,99,100,2,5),
    (6,290,450,994,1000,27,100),
    (6,450,650,996,1000,1,4),
    (8,650,900,997,1000,6,25),
    (8,900,1200,998,1000,11,50),
    (10,1200,1800,9986,10000,1,5),
    (12,1800,2400,999,1000,19,100),
    (15,2400,3200,9992,10000,9,50),
    (20,3200,4300,9994,10000,17,100),
    (30,4300,6200,99955,100000,4,25),
    (50,6200,7500,9996,10000,3,20),
    (100,7500,10000,9997,10000,3,20),
]

if __name__=='__main__':
    end=3
    for low,high,*params in BASE:
        assert low==end<high
        E=growth(bound(*params),*params[2:])
        for j in (low,high):
            test(2,j,*params,E)
        end=high
    assert end==56
    end=1
    prev=3
    cases=0
    for start,low,high,*params in CONES:
        assert low==end<high and start>=prev
        E=growth(bound(*params),*params[2:])
        for p in range(start,2*start):
            for j in (p*low,p*high):
                test(p,j,*params,E)
                cases+=1
        end,prev=high,start
        print(start,end)
    assert cases==572 and end==10000 and prev==100
    print(cases,"cone endpoints")
