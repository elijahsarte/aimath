"""OpenAI Codex. Cauchy kernel L1 estimates for orders two through four."""
from inverse_anchor_cap import Q,Path,json,A,D,reprice,P0,P1,interval_lower,bounds,verify,THIRTEEN,bound
from inverse_hermite import phase4,I,upper_sqrt,R


def kernels():
    assert __debug__ and R==Q('.59')
    def estimate(rho,n):
        y=(R/rho)**2
        assert 0<y<1 and rho<1
        # Integral of |1-x exp(i theta)|^(-2) and its square.
        second=1/(1-y)
        fourth=(1+y)/(1-y)**3
        third=upper_sqrt(second*fourth)
        remainder=y*upper_sqrt(second)
        raw={2:y*second+remainder/3,3:2*y*third+remainder,
             4:y*(5+y)*fourth+remainder/3}
        return R*raw[n]/(1-rho**2)
    result=[estimate(Q(i,100),n) for i,n in zip((82,86,89),(2,3,4))]
    for k in range(2,501):
        assert Q(k**2,k+1)==k-1+Q(1,k+1)
        assert Q(k**3,k+1)==k*(k-1)+Q(k,k+1)
        assert Q(k**4,k+1)==k**3-k**2+k-1+Q(1,k+1)
        from math import comb
        assert k**3-k**2+k-1==5*comb(k+1,3)+comb(k-1,3)
    assert all(est<hi for est,hi in zip(result,map(Q,('2.381','10.697','56.002'))))
    print('derivative ceilings in trillionths',[v*10**12//1+1 for v in result])
    return result


def fourth(a,d,provider=kernels):
    assert 0<a<=Q('.1') and 0<=d<=1
    P2,P3,P4=provider()
    t,v=I(0,a),I(d)
    x=t*t
    scale=(1-v*v)/4
    out=Q(0)
    third_weight=I(0)
    for sign in (1,-1):
        den=1+sign*v*x
        p=scale/(den*den)
        q=-2*sign*v*p/den
        r=-3*sign*v*q/den
        s=-4*sign*v*r/den
        w=(I(Q(1,2))-(1-v)*(1-x)/(4*den) if sign==1 else (1+x)*(1-v)/(4*den))
        w1=2*t*p
        w2=2*p+4*x*q
        w3=12*t*q+8*t*x*r
        w4=12*q+48*x*r+16*x*x*s
        third_weight-=w4
        g,h,j,k=(l-r for l,r in zip(phase4(sign,t,x),phase4(v,t,x)))
        out+=P0*w4.mag()+P1*(4*w3*g+6*w2*h+4*w1*j+w*k).mag()
        out+=P2*(6*w2*g*g+12*w1*g*h+w*(3*h*h+4*g*j)).mag()
        out+=P3*(4*w1*g*g*g+6*w*g*g*h).mag()+P4*(w*g*g*g*g).mag()
    return out+P0*third_weight.mag()


def ceiling(provider=kernels):
    assert __debug__ and A==Q(3,40) and D==Q(1,2)
    assert bounds() and verify(THIRTEEN)<P1 and bound()<Q('1.769')
    rows=json.loads(Path(__file__).with_name('inverse_anchor.json').read_text())
    slope=1-sum(rows[0][3])/Q(10**14)
    assert slope==Q(31875060749671,10**14)
    C=2*P0/(1-A**2)**3+P1*A*(4/(1-A**4)+2)+2*Q('1.769')
    K=fourth(A,D,provider)
    def margin(t):
        return reprice(rows,t)[A,D]-A*A*(K*A*A/24+C/8)-t
    t=Q('.455')
    top=t+Q(margin(t)*10**12//slope,10**12)
    assert margin(top)>=0 and margin(top+Q(1,10**12))<0
    g=margin(top)/A**2+C/8
    assert interval_lower(g,g,C,2*D)>=0 and interval_lower(g,Q(0),C,1-D)==0
    print('fourth derivative upper bound in millionths',K*10**6//1+1)
    print('Hermite band in trillionths',top*10**12)
    return top


if __name__=='__main__':
    ceiling()
