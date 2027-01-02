"""OpenAI Codex. Frequency transfer and joint charges for the fourth row at p=5."""
from saturated_cross import Q,P,positive


def verify():
    x=P({(1,0):Q(1,10)})+Q(9,10)
    w=2+12*x+91*x*x
    h=(8+56*x)*Q(1,6)
    b=(h-Q(63,20))*Q(75,64)*Q(49,50)
    D=143*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    M=Q(9,2)
    l=Q(13,5)
    q=M*(l*w-(l-1)*M*b)*w
    den=(l-1)*w+4*M*b
    ts=[D*den-2*q-(18+76+Q(12,5)+Q(2,3)*b)*den,h-b-Q(15,8),
        w-11*b,b, q-Q(5,2)*w*den]
    assert Q(21,20)*((132**2)/Q(3)+22**2/Q(5)+Q(4,7))+Q(21*121,9)<Q(9,2)*11*143
    assert 143*Q(361,1000)>Q(9,2)*11
    # Young remainder in the frequency transfer
    j=P({(1,0):1})+5
    for k in range(5,26):
        B=Q(21,20)*(k-Q(3,2))
        assert B*(k-2)<=Q(4,5)*k*k*(B-(k-2))
    j=j+21
    rhs=Q(21,20)*(j-Q(3,2))
    assert min((Q(4,5)*j*j*(rhs-(j-2))-(j-2)*rhs).values())>0
    assert 4*Q(4,5)*Q(33,2)/3<18
    assert 11*(Q(121,143)+18)/90<Q(12,5)
    # Entries divided by r for the 01 and 12 cross terms
    u=[-132,-22,-2]
    v=[12,-12,4]
    f=[-6,2,0]
    d=[-2,1,0]
    powers={(0,0):(x*x,x),(0,1):(x,1),(0,2):(x,1),
            (1,1):(x,1),(1,2):(1,1),(2,2):(1,1)}
    cap=[[210,36,29],[0,71,27],[0,0,9]]
    for (i,j),(a,c) in powers.items():
        val=Q(11,10)*(Q(u[i]*u[j],143)+Q(v[i]*v[j],2))*a+(f[i]*f[j]-9*Q(15,8)*d[i]*d[j])*c
        if i==j==0:val+=28*x*x
        for s in (-1,1):
            ts.append(s*val+cap[i][j]+P({(0,0):0}))
    assert 210+36*Q(3,10)+29*Q(1,5)<3*76
    assert 71+36*Q(10,3)+27<5*76 and 9+29*5+27<7*76
    return sum(positive(p) for p in ts)


if __name__=='__main__':
    assert __debug__
    print(verify(),'polynomial coefficients passed')
