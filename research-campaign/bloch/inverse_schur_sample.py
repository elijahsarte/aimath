"""OpenAI Codex. Derivative samples in the recursion-weighted Parseval estimate."""
from inverse_schur import ROWS,Q,R,upper_sqrt,ceiling
from inverse_moment_cap import mul
from pathlib import Path
import json

FILE=Path(__file__).with_suffix('.json')
D=10**7


def estimate(n,row,d,atoms):
    rho,*data=[Q(t,D) for t in row]
    assert __debug__ and n in (2,3,4) and d in (1,-1) and R<rho<1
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
    K=[Q(0),Q(0)]+[x**k*k**n/(k+1) for k in range(2,N+m)]
    L=[sum(K[k+j]*c for j,c in enumerate(p)) for k in range(N)]
    ratio=x**2*(1+Q(1,N+m))**(2*n-2)
    assert ratio<1 and budget>0
    factor=sum(abs(c)*x**j for j,c in enumerate(p))
    tail=x**N*(N+m)**(n-1)*factor*upper_sqrt(1/(1-ratio))
    dx,dy={2:(-d,0),3:(0,-d),4:(d,0)}[n]
    fixed=Q(0)
    residual=[[dx*l,dy*l] for l in L]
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


def kernel():
    rows=json.loads(FILE.read_text())
    values=[]
    keys=[(n,row,d) for n,row in enumerate(ROWS,2) for d in (1,-1)]
    for key,atoms in zip(keys,rows,strict=True):
        val=estimate(*key,atoms)
        print(*key[::2],val*10**12//1+1,flush=True)
        values.append(val)
    caps=[max(values[j:j+2]) for j in (0,2,4)]
    assert all(x<Q(y) for x,y in zip(caps,('1.774','7.549','52.319'),strict=True))
    from inverse_second import bound
    assert values[1]<Q("1.165")
    caps[0]=max(values[1],min(values[0],bound()))
    return caps


if __name__=='__main__':
    assert ceiling(kernel)>Q('.456979468291')
