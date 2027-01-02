"""OpenAI Codex. Exact product-variable form for the saturated p=3 seventh row."""
from saturated_cross import P,Q,positive
from math import comb


def sparse_pd(A):
    # A is the upper triangle in increasing order of total degree.
    for i,row in enumerate(A):
        pivot=row[i]
        assert pivot>0,(i,pivot>0)
        active=[j for j,u in row.items() if j>i and u]
        for j in active:
            c=row[j]/pivot
            for k in active:
                if k>=j:
                    A[j][k]=A[j].get(k,0)-c*row[k]


def block(lo,hi,t):
    r=P({(1,0):hi-lo})+lo
    x=r*r
    delta=1+(-1)*x
    w=2+8*x+45*x*x
    h=(8+40*x)*Q(1,6)
    D=42*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    b=(h-3)*Q(3,2)
    scale=b*x
    charge=Q(1,5)/t*w*(delta+t*t)+10*delta*delta
    N=17
    indices=[(j,) for j in range(2,N+1)]
    indices+=[(i,j) for i in range(2,N) for j in range(i,N) if i+j<=N+1]
    indices.sort(key=sum)
    M={}
    def add(c,vec):
        for u,v in vec:
            for p,a in vec:
                i,j=indices.index(u),indices.index(p)
                if i<=j:
                    M[i,j]=M.get((i,j),P())+c*v*a
    def W(j):
        return [((i,j-i),1 if 2*i==j else 2) for i in range(2,j//2+1)]
    for k in range(2,N+1):
        d=(D-charge-(50+20*(k>=7))*delta)*(2*k-1)-4*w*x*Q(1,k+2)
        add(scale*d-w*w*x*Q(k*k,k+1),[((k,),1)])
    for key in indices:
        if len(key)==2:
            i,j=key
            c=50+10*(i>=7)+10*(j>=7)-45*(i+j>=N)
            add(scale*c*(2*i-1)*(2*j-1)*(1 if i==j else 2),[(key,1)])
    y,z,u,Y=(2,),(3,),(4,),(2,2)
    add(scale*(Q(4,3)*w-Q(16,3)*b+3*h-20*x*x),[(y,1)])
    add(scale*9*(h-b),[(y,-2*r),(z,1)])
    add(-4*scale,[(y,-3*r),(z,1)])
    add(-Q(1,2)*scale,[(y,12*x),(z,-12*r),(u,4),(Y,6)])
    add(-Q(1,42)*scale,[(y,-56*x),(z,-14*r),(u,-2),(Y,7)])
    for j in range(3,N+1):
        add(4*w*scale*Q(1,j+1),[((j,),1),((j-1,),-1*r)]+[(i,Q(v,2)) for i,v in W(j)])
    for j in range(4,N+1):
        L=[((j,),1),((j-1,),-2*r),((j-2,),x)]
        C=4*b*(Q(1,2)+Q(1,j+1))-10*(j==4)
        B=8*(1-Q(2,j+1))*(1-Q(3,2*j+2))
        add(-1*scale*C*(1+Q(7,200)*(j>=6)),L+W(j)+[(i,-1*r*v) for i,v in W(j-1)])
        add(-B*scale,[(i,-1*r*v) for i,v in L]+
            [((2,j-1),2),(tuple(sorted((3,j-2))),3),((2,j-2),-6*r)])
    add(-50*b*delta*(1+x),[(y,1)])
    add(100*scale,[(y,1),(Y,1)])
    add(-100*scale,[(y,1)])
    add(200*b-100*scale,[(Y,1)])
    add(-450*scale,[((N,),1)])
    add(-150*scale,[((N-1,),1)])
    tests=[b,w*w-4*b*w,(D-charge-70*delta-19)*b-w*w*Q(1,2)]
    nums=sum(positive(f) for f in tests)
    m=max(i for F in M.values() for i,j in F)
    for d in range(m+1):
        A=[{} for _ in indices]
        for (a,k),F in M.items():
            A[a][k]=sum(v*comb(m-i,d-i) for (i,j),v in F.items() if i<=d)
        sparse_pd(A)
    return len(indices),m+1,nums


if __name__=='__main__':
    assert __debug__
    for l,h,t in [(920,970,325),(970,990,195),(990,1000,85)]:
        print(l,block(Q(l,1000),Q(h,1000),Q(t,1000)))


def auxiliary():
    def s2(n):
        return sum(Q(1,(2*i-1)*(2*n-2*i-1)) for i in range(2,n-1))
    assert all(s2(n)<=Q(n+2,50) for n in range(4,20))
    assert Q(1,6)<Q(20+2,50)
    assert s2(17)<Q(9,100) and Q(1,31)<Q(9,100)
    assert all(3*sum(s2(k) for k in range(4,n-1))<=Q(7,50)*(2*n-3)
               for n in range(6,20))
    assert 3*Q(9,100)<2*Q(7,50)
    assert 20*(1+Q(200,7))*Q(7,50)/9<10
    assert Q(207,200)*30*(Q(1,2)+Q(1,19))<18
    assert 23+Q(2,19)+Q(24,19**2)+Q(7,200)*17<25
    assert 3*(Q(40,6*31)+Q(9,10*31))<Q(4,5)
    assert 3*(18*4*Q(1,10)+8*Q(4,5))<45
    assert 19*35>600 and Q(92,100)**2<Q(17,20)
    print('auxiliary estimates passed')


if __name__=='__main__':
    auxiliary()
