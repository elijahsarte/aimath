"""OpenAI Codex. Discover violated derivative disks at the dual residual."""
from inverse_stationary_gate import Q,s,read,UNIT,lower,hint,Path,FILE,TemporaryDirectory,run
from inverse_stationary import objective,row_feature,boxes
from math import atan2, tan
import json


def violated(i,dual,lam,beta,extra,rho):
    # Recover the primal minimizer for the boxes intersected with one ellipsoid.
    atoms,_=s.j.triple(Q(0),Q(0))
    res=[complex(x/s.D,y/s.D) for x,y in objective(i)[0]]
    for k in range(2,s.j.N+1,2):
        res[k-2]+=complex(float(lam),float(k*beta))*float(s.R**(k+1)/(k+1))
    for j,w in dual:
        if not w:
            continue
        feature,_=row_feature(j,atoms,extra)
        for k,(x,y) in enumerate(feature):
            res[k]+=complex(x/s.D,y/s.D)*float(w)
    return cut_rows(res,rho)


def cut_rows(res,rho):
    budget=1/(1-rho*rho)**2-1
    bs=list(map(float,boxes()))
    weights=[rho**(2*k) for k in range(2,s.j.N+1)]
    lo,hi=0.,1.
    for _ in range(70):
        tau=(lo+hi)/2
        if sum(min(b*b*w,abs(z)**2/(tau*tau*w)) for z,b,w in zip(res,bs,weights))>budget:
            lo=tau
        else:
            hi=tau
    coeff=[-z.conjugate()*min(b/(abs(z)+1e-100),1/(hi*w)) for z,b,w in zip(res,bs,weights)]
    n=s.j.GRID
    assert n==80
    violations=[]
    for a in range(-72,73):
        for b in range(-72,73):
            if not 0<a*a+b*b<=5184:
                continue
            z=complex(a/n,b/n)
            x=0j
            for c in reversed(coeff):
                x=x*z+c
            x=x*z*z+1
            margin=abs(x)-1/(1-abs(z)**2)-1.36*abs(z)**101*(102+1/(1-abs(z)))/(1-abs(z))
            if margin>1e-8:
                violations.append((margin,a,b,x))
    violations.sort(reverse=True)
    chosen=[]
    for margin,a,b,x in violations:
        if any((a-u)**2+(b-v)**2<10 for u,v,*_ in chosen):
            continue
        t=tan(-atan2(x.imag,x.real)/2)
        v=10**7
        u=round(t*v)
        chosen.append([a,b,v*v-u*u,2*u*v,v*v+u*u])
        if len(chosen)>=18:
            break
    return chosen


def improve(i,x,source,exe,rho=.95,rounds=8,target=Q('.44875')):
    a,b,pairs=x
    extra=list(source['extra'])
    dual=[(k,Q(w,UNIT)) for k,w in pairs]
    lam,beta=Q(a,UNIT),Q(b,UNIT)
    best=None
    for step in range(rounds+1):
        v=lower(i,dual,lam,beta,extra,target)
        y=s.geometry(i)[0][1]
        print(i,step,len(dual),float(lam),float((target-v)/y) if y else float(v-target),flush=True)
        if best is None or v>best[0]:
            best=v,[int(lam*UNIT),int(beta*UNIT),[[k,int(w*UNIT)] for k,w in dual],extra[len(source['extra']):]]
        if step==rounds:
            break
        old=len(extra)
        extra.extend(violated(i,dual,lam,beta,extra,rho))
        keys=dict(dual)
        for k in range(426+old,426+len(extra)):
            keys[k]=Q(0)
        dual,lam,beta=hint(i,list(keys.items()),lam,beta,extra,exe,rho,90,target=target)
        dual=[p for p in dual if p[1]]
    return best[1]


def generate(indices,**kwargs):
    data=read('shifted_circle52.json')
    old=json.loads(FILE.with_name('inverse_support.json').read_text())
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return {str(i):improve(i,old[str(i)],data,exe,**kwargs) for i in indices}


def scatter():
    from inverse_support import generate as extra_support
    from inverse_scatter import pack,CHAIN
    first=[45,54,59,64,232,239,242,244,246,249,251,128]
    out=generate(first,rounds=7,target=Q('.449'))
    second=[109,25,212,192]
    base=extra_support(second)
    data=read('shifted_circle52.json')
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i in second:
            out[str(i)]=improve(i,base[str(i)],data,exe,rounds=7,target=Q('.44910'))
    return pack(out,CHAIN)


if __name__=='__main__':
    print(json.dumps(scatter(),separators=(',',':')))
