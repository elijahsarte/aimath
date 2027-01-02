"""OpenAI Codex. Numerical support search for both angular derivatives."""
from math import sqrt
from cmath import log

R=.59


def score(p,degree=1):
    rho=p[0]
    if not .73<rho<.97:
        return 2.
    rows=[(complex(x,y),complex(m,l)) for x,y,m,l in zip(p[1::4],p[2::4],p[3::4],p[4::4])]
    if any(abs(z)>=rho for z,w in rows):
        return 2.
    base=sum(abs(w)/(1-abs(z)**2)-w.real for z,w in rows)
    assert degree in (0,1,2)
    second=abs(((2j)**degree if degree else -1)*R**2/3-sum(w*z*z for z,w in rows))
    cap=1/(1-rho**2)**2-1
    x=R**2/rho**2
    ss=sum((k**degree/(k+1))**2*x**k for k in range(3,65))
    for z,w in rows:
        y=R*z.conjugate()/rho**2
        if abs(y)<1e-6:
            return 2.
        H=y**3/(1-y)+log(1-y)/y+1+y/2+y*y/3
        coeff=1j*H if degree==1 else H-y**3*(3-2*y)/(1-y)**2
        if degree==0:
            coeff=H-y**3/(1-y)
        ss-=2*(w.conjugate()*coeff).real
        for t,b in rows:
            y=z*t.conjugate()/rho**2
            ss+=(w*b.conjugate()*y**3/(1-y)).real
    if ss<=0:return 2.
    if second**2*(cap-rho**4)>=rho**8*ss:
        value=second+sqrt((cap-rho**4)*ss)
    else:
        value=sqrt(cap*(ss+second**2/rho**4))
    return R*(base+value)


def search(p,n=1400,step=.012,degree=1,convert=lambda t:t):
    k=len(p)
    points=[(score(convert(p),degree),p)]
    for i in range(k):
        q=p.copy()
        q[i]+=step
        points.append((score(convert(q),degree),q))
    def at(q):
        return score(convert(q),degree),q
    for _ in range(n):
        points.sort()
        m=[sum(vals)/k for vals in zip(*(p for s,p in points[:-1]))]
        def trial(t):
            return at([x+t*(x-y) for x,y in zip(m,points[-1][1])])
        v=trial(1)
        if v[0]<points[0][0]:
            points[-1]=min(v,trial(2))
        elif v[0]<points[-2][0]:
            points[-1]=v
        else:
            half=trial(.5 if v[0]<points[-1][0] else -.5)
            if half[0]<min(v[0],points[-1][0]):
                points[-1]=half
            else:
                for i in range(1,k+1):
                    points[i]=at([(x+y)/2 for x,y in zip(points[i][1],points[0][1])])
    return min(points)


def separate(p,degree=1):
    from cmath import exp
    rho=p[0]
    rows=[(complex(x,y),complex(m,l)) for x,y,m,l in zip(p[1::4],p[2::4],p[3::4],p[4::4])]
    def gap(k):
        return ((1j*k)**degree if degree else -1)/(k+1)*(R/rho)**k-sum(w*(z/rho)**k for z,w in rows)
    ss=sum(abs(gap(k))**2 for k in range(3,100))
    cap=1/(1-rho**2)**2-1
    a=min(1,abs(gap(2))*sqrt(cap/(ss+abs(gap(2))**2))/rho**2)
    coeff=[1,0,a*gap(2).conjugate()/abs(gap(2))]
    coeff.extend(sqrt((cap-rho**4*a*a)/ss)*gap(k).conjugate()/rho**k for k in range(3,100))
    def check(z):
        v=0j
        for c in reversed(coeff):
            v=z*v+c
        return (abs(v)*(1-abs(z)**2),z,v.conjugate()/abs(v))
    _,z,w=max((check(r*exp(.02j*i)) for i in range(314) for r in (.4,.55,.65,.72,.78,.82)
              if r<rho-.01),key=lambda a:a[0])
    return [z.real,z.imag,w.real*.002,w.imag*.002]


def expand(p,count=3,degree=1):
    for _ in range(count):
        s,p=search(p+separate(p,degree),n=2400,step=.003,degree=degree)
        print(s,[round(x*10**6) for x in p],flush=True)
    return p


if __name__=='__main__':
    p=[.846,.65,.069,.213,.394]
    for add in ([],[.574,.4,.03,.01],[.785,-.14,-.01,.02]):
        s,p=search(p+add)
        print(s,[round(x,6) for x in p],flush=True)
