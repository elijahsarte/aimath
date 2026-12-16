"""Two extra disks inside each pulled-back second face."""
from reflection_gain import gain_bound,Q,AG
from harmonic import up
from math import comb


def wings():
    a,b,R=Q('.32'),Q('.086'),Q('.59')
    assert a-b>Q('.233') and 3*a*a>4*b*b and a+b<R
    assert Q('5.098')-Q('2.259')*a+a*a>(Q('2.025')+b)**2
    assert Q('2.025')**2>Q('4.099')
    x,y=a/R,b/R
    K=36
    d0=d1=Q(0)
    for j in range(3,K,3):
        d0+=(j+1)*x**(2*j)
        d1+=(j+1)*sum(Q(comb(j,i)**2,i+1)*x**(2*(j-i))*y**(2*i) for i in range(1,j+1))
    z=(x+y)**2
    tail=z**K*((K+1)-K*z)/(1-z)**2
    low=1-up(Q('1.82')*(d0+tail))
    f=up(Q('1.82')*(d1+tail))/low
    assert low>0 and f<Q('.505')
    k,K=Q('5.098'),Q('5.099')
    c,C=Q('2.257'),Q('2.259')
    assert c*c<k and C*C>K
    u,U=3*k/(1+K+K*K),3*K/(1+k+k*k)
    d,D=1/(2*C),1/(2*c)
    loss=0
    for sign in [1,-1]:
        if sign==1:
            p=u+2*a*u*d+a*a
            P=U+2*a*U*D+a*a
            l=1/U+2*a*d+a*a
            m=(u*d+a)/P-(D+a)/l
        else:
            p=u-2*a*U*(K+1)*D+a*a
            P=U-2*a*u*(k+1)*d+a*a
            l=1/U-2*a*(K+1)*D+a*a
            L=1/u-2*a*(k+1)*d+a*a
            assert U*D<a/2<d
            m=(a/2-U*D)/P+(d-a/2)/L
        assert min(p,l)>b*b and 2*Q('.708')**2>1
        err=b*Q('.708')*(1/(p-b*b)+1/(l-b*b))
        assert m>err*f
        loss+=3*b*b*(m-err*f)**2/(1+f*f)
        print('test',sign,float(m),float(err),float(f))
    print('additional',float(loss))
    return loss


if __name__=='__main__':
    total=gain_bound()+wings()
    t=Q('.00046417')
    gain=Q('.002022')*t-(Q('1.05306196')-total+Q(9,8))*t*t
    print('combined',float(total),float(AG/(1+gain)))
    assert total>Q('.0106859')
    assert AG/(1+gain)<Q('.471861430932')
