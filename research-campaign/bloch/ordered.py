"""Word order and active shear tests for the mirror deformation."""
from functools import lru_cache
from angular_layers import S,Q,DEN,reflect,up,logup,ceil,geometry,AG,angular,remainder,product


@lru_cache(maxsize=None)
def support(word):
    line=S(1),[S(int(i==word[-1])) for i in range(3)]
    for i in reversed(word[:-1]):
        line=reflect(line,i)
    p,h=line
    if p.sign()<=0:
        return None
    x=(3*h[0]-sum(h))/(2*p)
    y=S(0,1)*(h[1]-h[2])/(2*p)
    X,Y=up(x)*DEN,up(y)*DEN
    assert X.denominator==Y.denominator==1
    U,V=-up(-x)*DEN,-up(-y)*DEN
    assert U.denominator==V.denominator==1
    return int(X),int(Y),int(U),int(V)


def tier(N,limit):
    assert __debug__ and limit>=4 and N>0
    end=Q('.577351')
    assert 3*end*end>=1 and end<1
    step=end.numerator
    M=end.denominator*N
    m=M*M
    scale=10**11
    sums=[0]*3
    for j in range(N):
        a=step*j
        b=a+step
        ca,cb=m-a*a,m-b*b
        sa,sb=2*M*a,2*M*b
        den=m+a*a
        maxima=[0]*3
        def visit(prefix,axes,mask,prev):
            choices=[]
            for i in range(3):
                if prefix and prefix[-1]==i:
                    continue
                word=prefix+(i,)
                center=support(word)
                if center is None:
                    continue
                x,y,u,v=center
                num=x*(ca if x>=0 else cb)+y*(sb if y>=0 else sa)
                low=u*(cb if u>=0 else ca)+v*(sa if v>=0 else sb)
                choices.append((word,i,num,low))
            bottom=max((item[3] for item in choices),default=0)
            for word,i,num,_ in choices:
                if num<bottom:
                    continue
                if prev is not None:
                    num=min(num,prev)
                if num<=den*DEN:
                    continue
                changed=mask|(1<<axes[i]) if prefix else 0
                n=changed.bit_count() if len(word)<limit else 3
                for k in range(mask.bit_count(),n):
                    maxima[k]=max(maxima[k],num)
                if n<3:
                    visit(word,tuple(axes[(2*i-q)%3] for q in range(3)),changed,num)
        visit((),(0,1,2),0,None)
        for k,num in enumerate(maxima):
            sums[k]+=ceil(logup(Q(num,den*DEN))*m*scale/den)
    return [6*Q(v,scale)*end/(N*Q('3.14159265')) for v in sums]


if __name__=='__main__':
    angular(64)
    s2,s3,s4=tier(8192,10)
    k2,k3=Q('1.501'),Q('3.000002')
    shape=Q('1.125001')
    total=s2+(k2-1)*s3+(k3-k2)*s4
    print(float(s2),float(s3),float(s4),float(total))
    t=Q(464,10**6)
    print(geometry(t,k3,shape))
    for s in product(range(-1,2),repeat=3):
        active=sum(x!=0 for x in s)
        if active<=1:
            remainder(s,t,Q(1))
        if active<=2:
            remainder(s,t,k2)
    gain=Q('.002022')*t-(total+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert total<Q('1.054666') and gain>Q('.000000468933')
    assert AG/(1+gain)<Q('.471861432182')
