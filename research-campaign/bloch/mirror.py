"""Three shear fields after removing the central-edge strip."""
from angular_layers import layer,geometry,Q,AG,angular,product,remainder

if __name__=='__main__':
    assert __debug__
    angular(64)
    s2,s3,s4=(layer(j,8192) for j in (2,3,4))
    k2,k3=Q('1.501'),Q('3.000002')
    shape=Q('1.125001')
    total=s2+(k2-1)*s3+(k3-k2)*s4
    print(float(s2),float(s3),float(s4),float(total))
    t=Q(430,10**6)
    print(geometry(t,k3,shape))
    for s in product(range(-1,2),repeat=3):
        active=sum(x!=0 for x in s)
        if active<=1:
            remainder(s,t,Q(1))
        if active<=2:
            remainder(s,t,k2)
    gain=Q('.002022')*t-(total+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert total<Q('1.22783') and gain>Q('.00000043442')
    assert AG/(1+gain)<Q('.471861448466')
