"""OpenAI Codex. Differentiate the quadratic support bound in the arc ordinate."""
from inverse_renew import Q,prepared,test
from section_derivative_disk import cap,s
from moving import I,J


def jet(lo,hi,b):
    S=s.S
    d=s.A0[1]
    assert s.A0[0]==0 and d>0 and 0<b<1
    y=J(I(lo,hi),1)
    a=1-b*b
    H=S*S+d*d+2*S*d*y
    v=H/(b*b)
    assert 0<v.x.a<=v.x.b<1
    K=S*S/(a*b*(1-a*a))
    T=b*(1+(S*S-d*d)/H)/S
    Y=4*b*b*d*d*(1-y*y)/(H*H)
    A=(1-a*a*v*v)/((1-v)*v)
    P=a*T
    L=S/(a*K)-(1+a*a)*T+2*a*(1+v)/v
    C=P+(v*v-a*a)/((1-v)*v)
    D=A*A-4*a*a/v
    assert A.x.a>0 and D.x.a>0
    return K*(C+((A+P)*L*L+Y*(1+a*a)*((A-P)*(1+a*a)-2*a*L))/(4*D))


def minimum(hi):
    a,b=750000,930000
    def price(j):
        return cap(hi,hi,Q(j,10**6))
    while a+4<b:
        c=(2*a+b)//3
        d=(a+2*b)//3
        if price(c)<price(d):
            b=d
        else:
            a=c
    return min(range(a,b+1),key=price)


LEVEL=Q('.451634952')
OFFSET=Q('.0175782548914')


def sharpen(l):
    limits=list(l)
    for i in (6,7,14,23):
        c,w,y=l[i]
        low,high=sorted([y,l[(i+1)%24][2]])
        r=Q(881831 if i<10 else 834126,10**6)
        slope=jet(low,high,r).d.a
        assert slope>Q('3.48' if i<10 else '.86')
        endpoint=cap(high,high,r)
        assert jet(high,high,r).x.a==endpoint==jet(high,high,r).x.b<c
        limits[i]=endpoint,w,y
        print(i,float(slope),float(endpoint),flush=True)
    return limits


def check():
    assert __debug__
    p,l=prepared()
    new=sharpen(l)
    assert test(p,new,LEVEL,LEVEL,OFFSET)
    assert not test(p,l,LEVEL,LEVEL,OFFSET)
    print('monotone',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
