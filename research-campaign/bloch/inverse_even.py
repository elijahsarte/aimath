"""OpenAI Codex. Exact projection test on the real even derivative."""
from inverse_exchange import *
from math import isqrt
from ellipsoid50 import penalty


def prepare(dual,extra):
    coeff=[0]*(s.j.N-1)
    for k in range(2,s.j.N+1,2):
        coeff[k-2]=s.D*s.R**(k+1)//(k+1)
    cost=0
    total=Q(1)
    atoms,_=s.j.triple(Q(0),Q(0))
    assert len(dict(dual))==len(dual)
    for idx,w in dual:
        assert type(idx) is int and w>0
        kind,z,eta,rhs=s.selected_row(idx,atoms,extra)
        cost+=s.ceil(w*rhs*s.D)
        total+=w
        if kind=='a2':
            coeff[0]+=s.D*w*z[0]//1
        else:
            a,b,d=s.triple_int(s.j.scale(eta,w))
            for k,(x,y) in enumerate(s.powers(z),2):
                if k%2==0:
                    coeff[k-2]+=(a*x-b*y)//d
    count=len(dual)+5
    W=s.ceil(total)
    err=penalty([abs(x)+2*(2*k*W+count) if k%2==0 else 0
                   for k,x in enumerate(coeff,2)])
    return coeff,s.R-Q(cost,s.D)-err-s.primitive_tail(s.R)


def proposal(dual,extra,exe,rho,rounds=150):
    atoms,_=s.j.triple(Q(0),Q(0))
    coeff,_=prepare([],[])
    data=[f'{len(dual)} {len(coeff)} {rounds} {rho}']
    scale=100
    for k,(x,bound) in enumerate(zip(coeff,boxes(),strict=True),2):
        data.append(f'{x*scale/s.D} 0 {float(bound)}')
    for i,w in dual:
        feature,rhs=row_feature(i,atoms,extra)
        data.append(f'0 {float(w*scale)} {float(rhs)}')
        data.extend(f'{x/s.D if k%2==0 else 0} 0' for k,(x,y) in enumerate(feature,2))
    result=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    weights=[Q(int(x),UNIT) for x in result.stdout.split()]
    assert len(weights)==len(dual) and min(weights)>=0
    return [(i,v) for (i,_),v in zip(dual,weights) if v]


def cuts(coeff,rho):
    budget=1/(1-rho*rho)**2-1
    bs=list(map(float,boxes()))
    weights=[rho**(2*k) for k in range(2,s.j.N+1)]
    lo,hi=0.,1.
    res=[x/s.D for x in coeff]
    for _ in range(70):
        tau=(lo+hi)/2
        if sum(min(b*b*w,z*z/(tau*tau*w)) for z,b,w in zip(res,bs,weights))>budget:
            lo=tau
        else:
            hi=tau
    coeff=[-z*min(b/(abs(z)+1e-100),1/(hi*w)) for z,b,w in zip(res,bs,weights)]
    n=s.j.GRID
    assert n==80
    violations=[]
    for a in range(73):
        for b in range(73):
            if not 0<a*a+b*b<=5184:
                continue
            z=complex(a/n,b/n)
            x=0j
            for c in reversed(coeff):
                x=x*z+c
            x=x*z*z+1
            margin=abs(x)-1/(1-abs(z)**2)-1.36*abs(z)**101*(102+1/(1-abs(z)))/(1-abs(z))
            if margin>1e-10:
                violations.append((margin,a,b,x))
    violations.sort(reverse=True)
    chosen=[]
    for margin,a,b,x in violations:
        if any((a-u)**2+(b-v)**2<5 for u,v,*_ in chosen):
            continue
        t=tan(-atan2(x.imag,x.real)/2)
        v=10**7
        u=round(t*v)
        chosen.append([a,b,v*v-u*u,2*u*v,v*v+u*u])
        if len(chosen)>=15:
            break
    return chosen


def discover(count=25):
    data=read('shifted_circle52.json')
    extra=list(data['extra'])
    dual=[(i,Q(0)) for i in range(426+len(extra))]
    best=None
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'curve')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for n in range(count):
            rho=.95 if n<15 else .92
            dual=proposal(dual,extra,exe,rho)
            c,v=prepare(dual,extra)
            print(n,len(dual),float(v),flush=True)
            if best is None or v>best[0]:
                best=v,[[[i,int(w*UNIT)] for i,w in dual],extra[len(data['extra']):]]
            old=len(extra)
            extra.extend(cuts(c,rho))
            dual.extend((426+j,Q(0)) for j in range(old,len(extra)))
    return best[1]
