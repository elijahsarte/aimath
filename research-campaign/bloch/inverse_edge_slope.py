"""OpenAI Codex. One-sided tangent along the antipodal boundary."""
from inverse_exchange import Q,s,read,UNIT,Path,TemporaryDirectory,run,row_feature,boxes,cut_rows,json
from functools import lru_cache
T=Q('.4515')
R=s.R
D=s.D
N=s.j.N
FILE=Path(__file__).with_suffix('.json')


@lru_cache(None)
def objective(t):
    x=t*t
    a=(1-x)/(4*(1+x))
    b=(1+x)/(4*(1-x))
    c=x/(1-x*x)
    h=t/(1+x)
    assert a-b+c==0 and 0<t<Q(1,2)
    y=s.j.conj(s.j.unit(t))
    z=s.j.mul(y,y)
    rows=[]
    for k,(p,q) in enumerate(s.j.powseq(z),2):
        sig=(-1)**k
        r=R**(k+1)/(k+1)
        rows.append(((b*p-a-c*sig)*r*D//1,(b*q-k*h*sig)*r*D//1))
    return rows


def hint(i,dual,lam,beta,extra,exe,rho,rounds,*,target=T):
    atoms,_=s.j.triple(Q(0),Q(0))
    res=objective(i)
    keys=list(dict(dual))
    active=dict(dual)
    scale=100
    data=[f'{len(keys)+2} {len(res)} {rounds} {rho}']
    for (x,y),bound in zip(res,boxes(),strict=True):
        data.append(f'{x*scale/s.D} {y*scale/s.D} {float(bound)}')
    for idx in keys:
        feature,rhs=row_feature(idx,atoms,extra)
        data.append(f'0 {float(active[idx]*scale)} {float(rhs)}')
        data.extend(f'{x/s.D} {y/s.D}' for x,y in feature)
    R=s.R
    for signed,value,cost in ((False,lam,target-R+s.primitive_tail(R)),(True,beta,Q(0))):
        data.append(f'{1000 if signed else 0} {float(value*scale)} {float(cost)}')
        for k in range(2,s.j.N+1):
            h=float(R**(k+1)/(k+1)) if k%2==0 else 0
            data.append(f'0 {h*k}' if signed else f'{h} 0')
    result=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    weights=[Q(int(x),10**12*scale) for x in result.stdout.split()]
    assert len(weights)==len(keys)+2 and min(weights[:-1])>=0
    return list(zip(keys,weights[:-2],strict=True)),weights[-2],weights[-1]


def evaluate(t,dual,lam,beta,extra):
    assert __debug__ and 0<=lam<=80 and abs(beta)<1 and len(dual)==len(dict(dual))
    res=[list(p) for p in objective(t)]
    for k in range(2,N+1,2):
        f=R**(k+1)/(k+1)
        res[k-2][0]+=lam*f*D//1
        res[k-2][1]+=beta*k*f*D//1
    atoms,_=s.j.triple(Q(0),Q(0))
    total=0
    cost=lam*(T-R+s.primitive_tail(R))
    cost+=2*s.primitive_tail(R)+(1+abs(beta))*R*s.j.tail(R)
    for idx,w in dual:
        assert type(idx) is int and w>0
        feature,rhs=row_feature(idx,atoms,extra)
        cost+=w*rhs
        total+=w
        for (x,y),r in zip(feature,res,strict=True):
            r[0]+=x*w//1
            r[1]+=y*w//1
    W=s.ceil(total)
    err=s.penalty([s.isqrt(x*x+y*y)+1+2*((2*k+1)*W+len(dual)+3)
                   for k,(x,y) in enumerate(res,2)])
    return -cost-err,res


def improve(t,exe,rounds=12,seed=None):
    data=read('shifted_circle52.json')
    extra=list(data['extra'])
    dual=[(k,Q(0)) for k in range(426+len(extra))]
    lam,beta=Q(5),Q('.35')
    if seed:
        old,weights,extra,la,be=seed
        assert Q(old)==t
        dual=[(i,Q(w,UNIT)) for i,w in weights]
        lam,beta=Q(la,UNIT),Q(be,UNIT)
    best=None
    for j in range(rounds+1):
        dual,lam,beta=hint(t,dual,lam,beta,extra,exe,.95,150)
        active=[(k,w) for k,w in dual if w]
        level,res=evaluate(t,active,lam,beta,extra)
        print(t,j,*map(float,(level,lam,beta)),flush=True)
        if best is None or best[0]<level:
            weights=[]
            cuts=[]
            for i,w in active:
                if i>=426:
                    cuts.append(extra[i-426])
                    i=425+len(cuts)
                weights.append([i,int(w*UNIT)])
            best=level,[str(t),weights,cuts,int(lam*UNIT),int(beta*UNIT)]
        old=len(extra)
        extra.extend(cut_rows([complex(x/D,y/D) for x,y in res],.95))
        dual.extend((426+i,Q(0)) for i in range(old,len(extra)))
    return best[1]


def generate(xs,rounds,previous=()):
    seeds={Q(row[0]):row for row in previous}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'edge')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return [improve(t,exe,rounds,seeds.get(t)) for t in xs]


def curvature(a,b):
    from moving import I,J
    from inverse_slope_cover import P0,P1
    assert Q(3,8)<=a<b<=Q(17,40)
    t=J(I(a,b),1)
    x=t*t
    A=(1-x)/(4*(1+x))
    B=(1+x)/(4*(1-x))
    C=x/(1-x*x)
    H=t/(1+x)
    g=-4/(1+x)
    return (P0*(A.dd.mag()+B.dd.mag()+C.dd.mag())+
            P1*((2*B.d*g.x+B.x*g.d).mag()+H.dd.mag())+
            Q('1.769')*B.x.mag()*g.x.mag()**2)


def third():
    from inverse_slope_cover import P0,P1
    from inverse_weighted_kernel import weighted
    P2,P3,_=weighted()
    t=Q(17,40)
    x=t*t
    W1=1/(1-x)**2
    W2=2*x*W1/(1-x)
    W3=3*x*W2/(1-x)
    g=max(Q('.55'),2*t-Q('.2'))
    h=4*t*x
    j=h*(1+4*x)
    return (P0*W3+3*P1*W2*g+3*W1*(P1*h+P2*g*g)+
            P1*j+3*P2*g*h+P3*g**3)


def check():
    from inverse_slope_cover import slope,THIRTEEN,bounds,bound,P1,interval_lower
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert R==Q('.59') and N==100 and third()<20
    costs={}
    for t,weights,extra,la,be in json.loads(FILE.read_text()):
        assert all(type(x)==int for x in [la,be]+[w for _,w in weights])
        t=Q(t)
        assert t not in costs and Q('.2')<=Q(be,UNIT)<=Q('.55')
        dual=[(i,Q(w,UNIT)) for i,w in weights]
        costs[t]=evaluate(t,dual,Q(la,UNIT),Q(be,UNIT),extra)[0]
        print('tangent',t,float(costs[t]),flush=True)
    xs=sorted(costs)
    assert xs[0]==Q(3,8) and xs[-1]==Q(17,40)
    for a,b in zip(xs,xs[1:]):
        value=interval_lower(costs[a],costs[b],curvature(a,b),b-a)
        print('interpolated',a,b,float(value),flush=True)
        assert value>=0


if __name__=='__main__':
    check()
