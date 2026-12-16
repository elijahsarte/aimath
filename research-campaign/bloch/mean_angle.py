"""Exact weighted Jensen refinement of the Bézier enclosure."""
from ordered import support, Q, DEN, logup, ceil, geometry, AG, angular, remainder, product


def projection(x, y, m, M, a, b):
    # Degree-two Bernstein coefficients for numerator and denominator.
    return ((x*(m-a*a)+y*2*M*a, m+a*a),
            (x*(m-a*b)+y*M*(a+b), m+a*b),
            (x*(m-b*b)+y*2*M*b, m+b*b))


def enclosure(center, m, M, a, b):
    x, y, u, v = center
    # Projection scaled by DEN. Round after division, not before.
    upper = max(-((-n)//d) for n,d in projection(x,y,m,M,a,b))
    lower = min(n//d for n,d in projection(u,v,m,M,a,b))
    assert lower <= upper
    return upper, lower


def mean_projection(control, m, a, b):
    # W <= m/(m+ab). Bound the weighted excess using chord + h^2/(2m^3).
    left,mid,right=control
    u,v=m+a*a,m+b*b
    term=(Q(3*left+2*mid+right,12*u*u)
          +Q(left+2*mid+3*right,12*v*v)
          +Q((left+mid+right)*(b-a)**2,6*m**3))
    return 1+term*(m+a*b)/DEN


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
        weight=m+a*b
        maxima=[0]*3
        controls=[[0]*3 for _ in range(3)]
        def visit(prefix,axes,mask,prev):
            choices=[]
            for i in range(3):
                if prefix and prefix[-1]==i:
                    continue
                word=prefix+(i,)
                center=support(word)
                if center is None:
                    continue
                num,low=enclosure(center,m,M,a,b)
                choices.append((word,i,num,low))
            bottom=max((item[3] for item in choices),default=0)
            for word,i,num,_ in choices:
                if num<bottom:
                    continue
                if prev is not None:
                    num=min(num,prev)
                if num<=DEN:
                    continue
                changed=mask|(1<<axes[i]) if prefix else 0
                n=changed.bit_count() if len(word)<limit else 3
                for k in range(mask.bit_count(),n):
                    maxima[k]=max(maxima[k],num)
                    x,y,_,_=support(word)
                    for h,(num_control,d) in enumerate(projection(x,y,m,M,a,b)):
                        controls[k][h]=max(controls[k][h],num_control-DEN*d)
                if n<3:
                    visit(word,tuple(axes[(2*i-q)%3] for q in range(3)),changed,num)
        visit((),(0,1,2),0,None)
        for k,num in enumerate(maxima):
            upper=min(Q(num,DEN),mean_projection(controls[k],m,a,b))
            sums[k]+=ceil(logup(upper)*m*scale/weight)
    return [6*Q(v,scale)*end/(N*Q('3.14159265')) for v in sums]


if __name__=='__main__':
    angular(64)
    s2,s3,s4=tier(8192,12)
    assert Q(".58") < s2 and Q(".34") < s3 and Q(".19") < s4
    k2,k3=Q('1.500603'),Q('3.000001')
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
    print("Exact candidate", AG/(1+gain))
    assert total<Q('1.053063') and gain>Q('.000000469279')
    assert AG/(1+gain)<Q('.471861432018')
