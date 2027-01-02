"""OpenAI Codex. Explicit rational disk certificate at p=4."""
from fractions import Fraction as F
from math import comb
from centroid_product import mul
from centroid_analytic import total, add, scale, norm_square, one, mul as times

eps=F(1,10**7)
c0=F(3,5)
c=F(601,1000)
S=F(8,25)
P0=[F(-1,56),F(51,280),F(-1179,1400),F(3261,1400),F(-233,175)]


def perturbation():
    assert c0+eps<c and 1/(1-c)**2<7
    assert 1+2*c-3*c*c>F(111,100)
    for s in range(4):
        g=mul([F(comb(7,i)) for i in range(4)],[1,2*c,c*c])[s]/comb(8,s)
        assert g<F(113,100)
        if s<3:
            assert 2*g/(1+2*c-3*c*c)<F(191,100)
        b=mul([F(comb(9,i)) for i in range(4)],[1,2*c,c*c])
        db=mul([F(comb(9,i)) for i in range(4)],[0,2,2*c])
        assert sum((s+1-j)*b[j] for j in range(s+1))<5*comb(8,s)
        assert sum((s+1-j)*db[j] for j in range(s+1))<3*comb(8,s)
    assert F(3,8)*(2+F(2,3)*c)<1
    assert 6*c-2<F(17,10)
    assert 2*(1/F(111,100)+F(113,100)*F(17,10)/F(111,100)**2)<6
    assert 2/(1-c)**2<13
    assert 1/F(7,2)+F(113,100)*13/F(7,2)**2<2
    assert 6/F(9,100)<67
    assert 2*(2+6*eps)*63*eps/F(25,4)**2<F(83,100000)**2
    assert (2*F(113,100)*67/F(7,2)+2)*eps+F(83,100000)<F(9,10000)
    assert S-F(9,10000)>F(319,1000)
    norm=673*eps/F(319,1000)+5*F(9,10000)/(S*F(319,1000))
    assert sum(map(abs,P0))/S<15
    assert 1/(1-c)**2<7 and norm+2*7*eps*15<F(46,1000)
    assert F(46,1000)*F(86,10)**7/7<23000


def polynomial():
    a=[F(0)]*10
    assert sum(P0)==S
    for i,b in enumerate(P0):
        assert i==4 or b==(-1)**(3-i)*mul([F(comb(9,j)) for j in range(4)],
                                          [1,2*c0,c0*c0])[i]/56
        row=mul([(-1)**j*comb(i,j) for j in range(i+1)],
                [comb(9-i,j) for j in range(10-i)])
        for j in range(10):
            a[9-j]+=b*row[j]/(2**j*S)
    out=[F(0)]*9
    for i in range(7,-1,-1):
        out[i+1]=a[i+2]/(i+1)
        a[i+1]-=4*a[i+2]
        a[i]-=4*a[i+2]
    assert abs(a[1])/2+abs(a[0]-2*a[1])/4<400
    out[0]=-F(8**8,8)
    return out


def disks():
    rho=F(18,1000)
    centers=[(F(x,10**6),F(y,10**6)) for x,y in (
        (8041729,0),(5693197,5631609),(5693197,-5631609),
        (19038,7951041),(19038,-7951041))]
    q=polynomial()
    for i,z in enumerate(centers):
        assert z[0]>rho and norm_square(z)<(F(81,10)-rho)**2
        for v in centers[:i]:
            assert norm_square(add(z,scale(v,-1)))>(2*rho)**2
        powers=[one]
        for _ in range(8):
            powers.append(times(powers[-1],z))
        shifted=[total(scale(powers[j-k],q[j]*comb(j,k)) for j in range(k,9))
                 for k in range(9)]
        assert norm_square(shifted[1])>2000000**2
        err=sum((abs(u)+abs(v))*rho**j for j,(u,v) in enumerate(shifted) if j!=1)
        assert err<1000
    assert 2000000*rho>1000+23000+400*F(81,10)
    return len(centers)


if __name__=='__main__':
    assert __debug__
    perturbation()
    print("certified rational disks and c endpoint",disks(),c0+eps)
