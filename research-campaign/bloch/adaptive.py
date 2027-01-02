"""Adaptive subdivision at ambiguous exits and clipped projections."""
from mean_angle import projection, enclosure, mean_projection
from ordered import support, Q, DEN, logup, ceil, geometry, AG, angular, remainder, product


def tier(N,limit,depth=6):
    assert __debug__ and limit>=4 and N>0
    end=Q('.577351')
    assert 3*end*end>=1 and end<1
    step=end.numerator
    assert depth>=0
    unit=1<<depth
    M=end.denominator*N*unit
    m=M*M
    scale=10**11
    sums=[0]*3
    leaves=0
    def integrate(j,size):
        nonlocal leaves
        ambiguous=False
        a=step*j
        b=a+step*size
        weight=m+a*b
        maxima=[0]*3
        controls=[[0]*3 for _ in range(3)]
        def visit(prefix,axes,mask,prev):
            nonlocal ambiguous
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
            possible=[r for r in choices if r[2]>=bottom and r[2]>DEN]
            if len(possible)>1 or any(r[3]<=DEN for r in possible):
                ambiguous=True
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
        if ambiguous and size>1:
            integrate(j,size//2)
            integrate(j+size//2,size//2)
            return
        leaves+=1
        for k,num in enumerate(maxima):
            upper=min(Q(num,DEN),mean_projection(controls[k],m,a,b))
            sums[k]+=size*ceil(logup(upper)*m*scale/weight)
    for j in range(N):
        integrate(j*unit,unit)
    print('leaves',leaves,flush=True)
    return [6*Q(v,scale)*end/(N*unit*Q('3.14159265')) for v in sums]


if __name__=='__main__':
    angular(64)
    s2,s3,s4=tier(8192,16)
    assert Q(".58") < s2 and Q(".34") < s3 and Q(".19") < s4
    k2,k3=Q('1.500603218'),Q('3.000000728')
    shape=Q('1.125')
    total=s2+(k2-1)*s3+(k3-k2)*s4
    print(float(s2),float(s3),float(s4),float(total))
    t=Q(46417,10**8)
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
    assert total<Q('1.05306196') and gain>Q('.00000046928003')
    assert AG/(1+gain)<Q('.471861432017531')
