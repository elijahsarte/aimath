"""OpenAI Codex. Merge two antipodal multipliers at a nearby free direction."""
from inverse_edge_alt import Q,SPLIT,json,panels,sweep,interior
from inverse_edge_half32 import base,XS,V,W,OUT,DATA,reprice,panel
from hybrid import (j,grouped_rows,norm_upper,upper_sqrt,penalty,D,triple_int,powers,
                    add_product,primitive_tail,ceil,isqrt,R)
from inverse_arc import UNIT


def point(row,s,h):
    key,weights,extra,lam=row
    assert __debug__ and len(lam)==3 and all(type(a) is int and a>=0 for a in lam)
    assert all(type(k) is type(w) is int and w>0 for k,w in weights)
    assert [i for i,w in weights if i>=426]==list(range(426,426+len(extra)))
    t,v=map(Q,key)
    rays,mass=j.triple(t,v)
    res=[[0,0] for _ in range(j.N-1)]
    for atom,w in zip(rays,mass,strict=True):
        a,b,d=triple_int((R*w,0))
        for k,(x,y) in enumerate(powers(j.scale(atom,R)),2):
            add_product(res,k-2,x,y,a,b,d*(k+1))
    z=j.unit(h)
    assert sum(x*x for x in z)==1
    assert lam[1]==0 and R>s
    total=Q(1)
    l=Q(sum(lam),UNIT)
    cost=ceil(l*(R-s+primitive_tail(R))*D)
    total+=l
    a,b,d=triple_int((-R*l,0))
    for k,(x,y) in enumerate(powers(j.scale(z,R)),2):
        if k%2==0:
            add_product(res,k-2,x,y,a,b,d*(k+1))
    data=dict(t=str(t),v=str(v),dual=[[i,str(Q(w,UNIT))] for i,w in weights],extra=extra)
    rows,coeff=grouped_rows(data)
    cost+=ceil(norm_upper(coeff)*D)
    total+=norm_upper(coeff)
    a,b,d=triple_int(coeff)
    add_product(res,0,D,0,a,b,d)
    for z,eta in rows.items():
        m=norm_upper(eta)
        if not m:
            continue
        rsq=z[0]**2+z[1]**2
        assert 0<rsq<=Q(81,100)
        rho=upper_sqrt(rsq)
        assert rho*rho>=rsq and rho<1
        cost+=ceil((m*(1/(1-rsq)+j.tail(rho))-eta[0])*D)
        total+=m
        a,b,d=triple_int(eta)
        for k,(x,y) in enumerate(powers(z),2):
            add_product(res,k-2,x,y,a,b,d)
    width=ceil(total)
    count=len(rows)+7
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*width+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)


def focus(row):
    a,b,c=row[3]
    t,v=map(Q,row[0])
    assert b==0 and a+c>0
    return t*(a+v*c)/(a+c)


def propose(row,s,h,exe):
    from inverse_rim import s as geom,residual,row_feature,boxes,run
    key,weights,extra,lam=row
    t,v=map(Q,key)
    atoms,_=j.triple(t,v)
    keys={}
    active=dict(weights)
    for i in list(active)+list(range(426+len(extra))):
        tag=geom.selected_row(i,atoms,extra)
        keys.setdefault(tag,i)
    blank=dict(t=str(t),v=str(v),extra=extra,dual=[],**{'lambda':['0']*3})
    res=residual(blank)
    data=[f'{len(keys)+1} {len(res)} 200 .95']
    for (x,y),bound in zip(res,boxes(),strict=True):
        data.append(f'{x*100/D} {y*100/D} {float(bound)}')
    for i in keys.values():
        feature,cost=row_feature(i,atoms,extra)
        data.append(f'0 {active.get(i,0)*100/UNIT} {float(cost)}')
        data.extend(f'{x/D} {y/D}' for x,y in feature)
    data.append(f'0 {sum(lam)*100/UNIT} {float(R-s+primitive_tail(R))}')
    for k,(x,y) in enumerate(powers(j.scale(j.unit(h),R)),2):
        f=-R/(k+1) if k%2==0 else Q(0)
        data.append(f'{float(x*f/D)} {float(y*f/D)}')
    result=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    proposed=list(map(int,result.stdout.split()))
    assert len(proposed)==len(keys)+1 and min(proposed)>=0
    cuts=[]
    dual=[]
    for i,w in zip(keys.values(),proposed[:-1],strict=True):
        if w:
            if i>=426:
                cuts.append(extra[i-426])
                i=425+len(cuts)
            dual.append([i,w])
    return [key,dual,cuts,[proposed[-1],0,0]]


LEVEL=Q('.45205')
BOT=Q('0.9')
FILE=DATA.with_name("inverse_edge_focus.json")


def seeds():
    from inverse_edge_452 import AUX
    rows=base()+[r for f in (AUX,OUT) for r in json.loads(f.read_text())
                 if tuple(r[0]) in {("7/20","9/10"),("7/20","19/20"),
                                    ("3/8","9/10"),("17/40","9/10")}]
    assert len(rows)==10
    return rows


def generate():
    from inverse_arc import TemporaryDirectory,run,Path
    result=[]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for seed in seeds():
            h=Q(round(focus(seed)*10**8),10**8)
            result.append([str(h),propose(seed,SPLIT,h,exe)])
    return result


def extra():
    rows=json.loads(FILE.read_text())
    assert __debug__ and len(rows)==10
    p={}
    for (angle,row),seed in zip(rows,seeds(),strict=True):
        h=Q(angle)
        assert row[0]==seed[0] and h==Q(round(focus(seed)*10**8),10**8)
        key=tuple(map(Q,row[0]))
        assert key not in p and row[3][1:]==[0,0]
        p[key]=point(row,SPLIT,h)
    keep=[r for r in json.loads(DATA.read_text()) if r[0]==["2/5","9/10"]]
    assert len(keep)==1
    p.update(reprice(keep,SPLIT))
    assert len(p)==11
    result={}
    for i in range(2,5):
        x,y=XS[i:i+2]
        for u,v in ((BOT,V),(V,W),(W,Q(1))):
            if i!=2 or u==BOT:
                result[x,y,u,v]=panel(p,x,y,u,v,SPLIT,n=2)
    assert len(result)==7 and min(result.values())>Q('.4520572')
    print('focused panel minimum',float(min(result.values())),flush=True)
    return result


def outer(p):
    prices=panels(p)
    improvements=extra()
    assert improvements.keys()<=prices.keys()
    for c,v in improvements.items():
        prices[c]=max(prices[c],v)
    assert len(prices)==32 and min(prices.values())>LEVEL
    print('full exterior',float(min(prices.values())),flush=True)


def check():
    assert __debug__ and LEVEL==Q('.45205')<SPLIT
    p=interior()
    outer(p)
    sweep(p)
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
