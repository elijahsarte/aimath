"""OpenAI Codex. Symmetric contacts yield a real coefficient objective."""
from inverse_contact_angles import Q,S
from hybrid import j,D,R,penalty,triple_int,add_product,powers,primitive_tail,ceil
from inverse_arc import UNIT,json,Path,run,TemporaryDirectory
from inverse_rim import s,residual,row_feature,boxes

def symmetric(x):
    t=x*x
    y=(1-3*t)/(t*(3-t))
    h=(1-x)/(1+x)
    atoms,weights=j.triple(x,y)
    rot=j.unit(x)
    a,b,c=[j.mul(rot,u)for u in atoms]
    assert b==(1,0) and a==j.conj(c) and weights[0]==weights[2]
    assert j.mul(rot,j.unit(h))==(0,1)
    return y,h

def lower(row):
    key,weights,extra,lam=row
    assert __debug__ and type(lam)is int and lam>=0
    assert all(type(i)is type(w)is int and w>0 for i,w in weights)
    assert [i for i,w in weights if i>=426]==list(range(426,426+len(extra)))
    x,y=map(Q,key)
    v,h=symmetric(x)
    assert y==v
    atoms,mass=j.triple(x,y)
    result=[[0,0]for _ in range(j.N-1)]
    for atom,w in zip(atoms,mass,strict=True):
        a,b,d=triple_int((R*w,0))
        for k,(p,q)in enumerate(powers(j.scale(atom,R)),2):
            add_product(result,k-2,p,q,a,b,d*(k+1))
    l=Q(lam,UNIT)
    a,b,d=triple_int((-R*l,0))
    for k,(p,q)in enumerate(powers(j.scale(j.unit(h),R)),2):
        if k%2==0:add_product(result,k-2,p,q,a,b,d*(k+1))
    cost=ceil(l*(R-S+primitive_tail(R))*D)
    total=1+l
    for i,w in weights:
        kind,z,eta,c=s.selected_row(i,atoms,extra)
        w=Q(w,UNIT)
        total+=w
        cost+=ceil(w*c*D)
        if kind=='a2':
            a,b,d=triple_int(j.scale(z,w))
            add_product(result,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,w))
            for k,(p,q) in enumerate(powers(z),2):
                add_product(result,k-2,p,q,a,b,d)
    err=[]
    for k,((p,q),(a,b)) in enumerate(zip(result,j.powseq(j.unit(x)),strict=True),2):
        err.append(ceil(abs(p*a-q*b))+2*(2*k*ceil(total)+len(weights)+7))
    return R-Q(cost,D)-penalty(err)-primitive_tail(R)

def propose(row,exe):
    key,weights,extra,lam=row
    x,y=map(Q,key)
    v,h=symmetric(x)
    assert v==y
    atoms,_=j.triple(x,y)
    active=dict(weights)
    keys={}
    for i in list(active)+list(range(426+len(extra))):
        keys.setdefault(s.selected_row(i,atoms,extra),i)
    rotation=[(float(a),float(b))for a,b in j.powseq(j.unit(x))]
    def real(feature):
        return [(p*a-q*b)/D for (p,q),(a,b)in zip(feature,rotation,strict=True)]
    base=dict(t=str(x),v=str(y),extra=extra,dual=[],**{'lambda':['0']*3})
    res=real(residual(base))
    lines=[f'{len(keys)+1} {len(res)} 200 .95']
    lines.extend(f'{z*100} 0 {float(b)}'for z,b in zip(res,boxes(),strict=True))
    for i in keys.values():
        feature,cost=row_feature(i,atoms,extra)
        lines.append(f'0 {active.get(i,0)*100/UNIT} {float(cost)}')
        lines.extend(f'{z} 0'for z in real(feature))
    lines.append(f'0 {lam*100/UNIT} {float(R-S+primitive_tail(R))}')
    lines.extend(f'{float(-R**(k+1)*(-1)**(k//2)/(k+1)) if k%2==0 else 0} 0'
                 for k in range(2,j.N+1))
    result=run([exe],input='\n'.join(lines),text=True,capture_output=True,check=True)
    w=list(map(int,result.stdout.split()))
    assert len(w)==len(keys)+1 and min(w)>=0
    dual=[]
    new=[]
    for i,n in zip(keys.values(),w[:-1],strict=True):
        if n:
            if i>=426:
                new.append(extra[i-426])
                i=425+len(new)
            dual.append([i,n])
    return [key,dual,new,w[-1]]

def cuts(row):
    from inverse_exchange import cut_rows
    key,weights,extra,lam=row
    x,y=map(Q,key)
    v,h=symmetric(x)
    assert v==y
    data=dict(t=str(x),v=str(y),dual=[[i,str(Q(w,UNIT))]for i,w in weights],
              extra=extra,**{'lambda':['0']*3})
    res=[]
    for k,((p,q),(a,b)) in enumerate(zip(residual(data),j.powseq(j.unit(x)),strict=True),2):
        z=(p*a-q*b)/D
        if k%2==0:
            z-=Q(lam,UNIT)*R**(k+1)*(-1)**(k//2)/(k+1)
        res.append(complex(float(a*z),-float(b*z)))
    return cut_rows(res,.95)

FILE=Path(__file__).with_suffix('.json')
X=Q(837,2000)
LEVEL=Q('.45265')

def generate():
    from inverse_clip_blend import FILE as SOURCE
    v,_=symmetric(X)
    _,seed=next((key,r) for key,r in json.loads(SOURCE.read_text()) if r[0]==['17/40','39/40'])
    row=[[str(X),str(v)],seed[1],seed[2],seed[3][0]]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'real')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return propose(row,exe)

def price():
    row=json.loads(FILE.read_text())
    assert row[0]==[str(X),str(symmetric(X)[0])]
    assert len(dict(row[1]))==len(row[1])
    p=lower(row)
    print('real price trillionths',p*10**12//1,flush=True)
    assert p>Q('.452662423446')
    return Q(p*10**12//1,10**12)

def verify():
    from inverse_contact_chord import passes,EAST
    from inverse_contact_cap import cap,prices,B
    assert __debug__ and LEVEL<S<B and cap()<B
    p=prices()
    p[X,symmetric(X)[0]]=price()
    assert len(p)==22 and all(v<B for v in p.values())
    n,rect=passes(EAST,p,LEVEL,24)
    print('real contact leaves',n,'failure',rect)
    assert n==67 and rect is None

if __name__=='__main__':
    verify()
