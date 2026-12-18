"""OpenAI Codex. Floating proposals for a weighted Hardy curvature bound."""
from math import sqrt, cos, sin, pi, atan



def objective(u,b,c,d,lamb,r=0,s=0):
    S=.59
    z=1j*.1375+S*u
    a=1-b*b
    y=abs(z/b)**2
    if y>=1 or y<=0 or a<=0 or lamb<=0 or abs(1+c+d+r)<1e-6:
        return 1e10
    L=S/a
    M=-L*S*u/z
    q=1+c+d+r
    H=M/q
    G=(L-(c+2*d+s)*H)/q
    tail=(abs(G+(3+y/(1-y))*H)**2+y*abs(H)**2/(1-y)**2)*y**3/(1-y)
    energy=(1-a*a)*(1+abs(c)**2/y)+abs(d)**2/y**2
    energy+=(1-y)/y**3*(abs(r)**2+(1-y)**2/y*abs(s-(3+y/(1-y))*r)**2)
    penalty=max(0,abs((G+2*H).conjugate()*y*y/(2*lamb)-a*d)-a*b*b*y)
    return (a*(G+c*(G+H))).real+tail/(4*lamb)+lamb*energy+abs(G+2*H)**2*y*y/(4*lamb)-lamb*penalty**2/y**2


def pattern(u):
    def score(b,x,y,z,w,r,m,n,p,q):
        return objective(u,b,complex(x,y),complex(z,w),r,complex(m,n),complex(p,q))
    xy=[.88,0,0,0,0,1.,0,0,0,0]
    best=score(*xy)
    for level in range(25):
        step=.1*.65**level
        for _ in range(80):
            old=best
            for i,scale in enumerate([.2,1,1,1,1,5,1,1,5,5]):
                for sign in (-1,1):
                    t=xy.copy()
                    t[i]+=sign*step*scale
                    val=score(*t)
                    if val<best:
                        xy,best=t,val
            if best==old:
                break
    return best,xy


if __name__=='__main__':
    points=sorted({(q,rev) for q in range(4) for i in range(64) for rev in (i/64,(1-i/64)/(1+i/64)) if rev<1})
    assert len(points)==508
    for i in (112,269):
        angles=[q*pi/2+2*atan(t) for q,t in points[i:i+2]]
        for theta in (angles[0],sum(angles)/2,angles[1]):
            u=complex(cos(theta),sin(theta))
            print(i,u,pattern(u),flush=True)
