"""OpenAI Codex. A fourth-order comparison annihilating the center term."""
from inverse_schur import ROWS,Q,R,upper_sqrt
from inverse_moment_cap import mul
from pathlib import Path
import json

from inverse_contact import M,C,S
FILE=Path(__file__).with_name("inverse_schur_sample.json")
D=10**7


def estimate(row,atoms):
    rho,*data=[Q(t,D) for t in row]
    assert __debug__ and R<rho<1
    p=[Q(1)]
    budget=1/(1-rho**2)**2
    for a in data:
        assert abs(a)<1
        q=p+[Q(0)]
        p=[b+a*c for b,c in zip(q,q[::-1],strict=True)]
        budget/=1-a*a
    assert p[0]==1
    budget-=1+p[1]**2
    m=len(data)
    x=R/rho
    N=200
    K=[Q(0),Q(0)]+[x**k*k**2*(k-1) for k in range(2,N+m)]
    L=[sum(K[k+j]*c for j,c in enumerate(p)) for k in range(N)]
    ratio=x**2*(1+Q(1,N+m))**6
    assert ratio<1 and budget>0
    factor=sum(abs(c)*x**j for j,c in enumerate(p))
    tail=x**N*(N+m)**3*factor*upper_sqrt(1/(1-ratio))
    fixed=Q(0)
    residual=[[l,Q(0)] for l in L]
    for a,b,c,f in atoms:
        assert all(type(v)==int for v in (a,b,c,f))
        z=Q(a,D),Q(b,D)
        r2=Q(a*a+b*b,D*D)
        assert 0<r2<1
        fixed+=upper_sqrt(Q(c*c+f*f,D*D))/(1-rho**2*r2)
        A=B=Q(0)
        for v in p[::-1]:
            A,B=mul((A,B),z)
            A+=v
        u,v=mul((A,B),(Q(c,D),Q(f,D)))
        tail+=upper_sqrt((u*u+v*v)*r2**N/(1-r2))
        for k in range(N):
            residual[k][0]-=u
            residual[k][1]-=v
            u,v=mul((u,v),z)
    fixed+=residual[0][0]-p[1]*residual[1][0]
    norm=upper_sqrt(sum(a*a+b*b for a,b in residual[2:]))
    return R*(fixed+upper_sqrt(budget)*(norm+tail))


def check():
    atoms=json.loads(FILE.read_text())
    assert __debug__ and len(atoms)==6
    k=estimate(ROWS[-1],atoms[4])
    assert 0<k<Q('50.438')
    L=Q('.48')
    A=24-2*L**2/5-L**4/80
    for target,u,t in [('.452','.0195','.008975'),('.45201','.0183','.00843'),
                       ('.45205','.0125','.005759')]:
        level,w,pair=map(Q,(target,u,t))
        assert S-level>M*w**2/8+C*w**3/24
        assert w<L/2 and pair<w*(L-w)
        assert k*pair**2*(1+pair/30)<2*(S-level)*A
        print('curvature',float(k),'target',target,'product',t)


if __name__=='__main__':
    check()
