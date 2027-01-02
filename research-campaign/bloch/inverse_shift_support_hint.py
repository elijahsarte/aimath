"""OpenAI Codex. Numerical proposal for a rotated shifted derivative functional."""
from math import sqrt
from inverse_slope_hint import search
import inverse_slope_hint as h

def score(p,args):
    R,c=args
    rho=p[0]
    if not R<rho<.99:
        return 20.
    rows=[(complex(x,y),complex(m,l)) for x,y,m,l in zip(p[1::4],p[2::4],p[3::4],p[4::4])]
    if any(abs(z)>=rho for z,w in rows):
        return 20.
    base=sum(abs(w)/(1-abs(z)**2)-w.real for z,w in rows)
    second=abs((1-2*c)*R**2-sum(w*z*z for z,w in rows))
    cap=1/(1-rho**2)**2-1
    x=R**2/rho**2
    ss=x**3/(1-x)*(1-2*c.real*(3+x/(1-x))+abs(c)**2*(9+6*x/(1-x)+x*(1+x)/(1-x)**2))
    for z,w in rows:
        y=R*z.conjugate()/rho**2
        coeff=y**3/(1-y)*(1-c*(3+y/(1-y)))
        ss-=2*(w.conjugate()*coeff).real
        for t,b in rows:
            y=z*t.conjugate()/rho**2
            ss+=(w*b.conjugate()*y**3/(1-y)).real
    if ss<=0:return 20.
    if second**2*(cap-rho**4)>=rho**8*ss:
        value=second+sqrt((cap-rho**4)*ss)
    else:
        value=sqrt(cap*(ss+second**2/rho**4))
    return .59*(1+base+value)

def trial(r,c):
    p=[.91,r+.075,-.01,-.19,-.02]
    old=h.score
    h.score=score
    try:
        for add in ([],[r+.07,.13,-.05,.08],[r+.07,-.13,-.05,-.08],[r,.3,.05,.08],[r,-.3,.05,-.08]):
            s,p=search(p+add,n=1000,step=.012,degree=(r,c))
            print(r,c,s,[round(x*10**6) for x in p],flush=True)
    finally:
        h.score=old

if __name__=='__main__':
    trial(.61,.95+.23j)
    trial(.728,.815+.04j)
