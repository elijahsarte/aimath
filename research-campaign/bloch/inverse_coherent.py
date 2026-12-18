"""OpenAI Codex. Vertical curvature from a coherent derivative-sample residual."""
from inverse_moment_cap import Q,I,J,V,U,B,R,split,upper_sqrt,mul,unit,midpoint
from inverse_top_strip import XS,W,HERE,cap,interval_lower,reprice,json
from functools import lru_cache

N=90
D=10**7
rho=Q('.90')
FILE=HERE.with_name('inverse_coherent.json')

DIV=(3,8)

def strips():
    for a,b,n in zip(XS[1:-1],XS[2:],DIV,strict=True):
        yield a,b,split(a,b,n),split(W,Q(1),n)


def generate():
    from inverse_coherent_hint import run
    return [run((x+y)/2,(W+1)/2) for a,b,X,Y in strips() for x,y in X]


@lru_cache(None)
def supports(data):
    assert len(data)%4==0 and all(type(x)==int for x in data)
    cost=total=0
    out=[[0,0] for _ in range(N)]
    for a,b,c,d in zip(data[::4],data[1::4],data[2::4],data[3::4],strict=True):
        assert a*a+b*b<=Q('.8')**2*D**2+2*D and a*a+b*b<Q('.81')**2*D**2
        norm=upper_sqrt(Q(c*c+d*d,D*D))
        cost+=norm/(1-Q(a*a+b*b,D*D))-Q(c,D)
        total+=norm
        x,y=c,d
        for k in range(1,N):
            x,y=mul((x,y),(a,b))
            out[k][0]+=x
            out[k][1]+=y
    return cost,total,[(Q(x,D**(k+1)),Q(y,D**(k+1))) for k,(x,y) in enumerate(out)]


def vertical(a,b,d,e,data):
    assert 0<a<b<=Q('.6') and 0<d<e<=1
    t=J(I(a,b))
    v=J(I(d,e),1)
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    u=U+B*(v-V)
    h=2*t/(1+x*v*v)
    rows=[]
    tail=0
    m=(a+b)/2
    n=(d+e)/2
    z=unit(-m)
    phases=[((Q(1),Q(0)),Q(0)),(mul(z,z),2*(b-a)),
            (mul(z,unit(m*n)),(1-d)*(b-a)+b*(e-d))]
    for (p,delta),w,g in zip(phases,(w1,w2,w3),(-u,-u,h-u),strict=True):
        c=w.dd
        l=2*w.d*g.x+w.x*g.d
        f=w.x*g.x*g.x
        tail+=c.mag()/N**2+l.mag()/N+f.mag()
        rows.append((p,delta,midpoint(c),midpoint(l),midpoint(f)))
    cost,total,sample=supports(tuple(data))
    powers=[p for p,*_ in rows]
    ss=0
    for k in range(2,N):
        X=Y=err=0
        for i,(p,delta,(c,dc),(l,dl),(f,df)) in enumerate(rows):
            powers[i]=mul(powers[i],p)
            r=c-k*k*f
            s=k*l
            if i==2 and k%2:
                r,s=-r,-s
            x,y=mul(powers[i],(r,s))
            X+=x
            Y+=y
            err+=dc+k*dl+k*k*df+k*delta*upper_sqrt(r*r+s*s)
        h=R**k/(k+1)
        x,y=sample[k]
        v=upper_sqrt((h*X-x)**2+(h*Y-y)**2)+err*h
        ss+=v*v/rho**(2*k)
    # For k>=N bound the coefficient by (k*tail+total)*.81^k.
    x=(Q('.81')/rho)**2
    ss+=(tail+total/N)**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
    return R*(cost+upper_sqrt(((1-rho**2)**-2-1)*ss))


def check(target=Q('.451')):
    rows=json.loads(FILE.read_text())
    assert __debug__ and len(rows)==sum(DIV) and XS[1:]==[Q(j,40) for j in range(15,18)]
    p=reprice(json.loads(HERE.read_text()),target)
    rows=iter(rows)
    for a,b,X,Y in strips():
        lo=interval_lower(p[a,W],p[b,W],cap((a,b,W,W),0),b-a)
        vals=[]
        for x,y in X:
            data=next(rows)
            vals.extend(vertical(x,y,d,e,data) for d,e in Y)
        val=lo-max(vals)*(1-W)**2/2
        print(a,b,float(max(vals)),float(val),flush=True)
        yield val


if __name__=='__main__':
    from inverse_slope_cover import slope,THIRTEEN,bounds,bound
    assert __debug__ and slope(THIRTEEN)<Q('.40819') and bounds() and bound()<Q('1.769')
    assert min(check())>=Q('.451')
