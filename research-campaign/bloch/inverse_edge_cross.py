"""OpenAI Codex. Direct same-map dual for two different shifted directions."""
from inverse_edge_real import (Q,GRID,s,source,UNIT,geometry,boxes,row_feature,
                               run,Path,TemporaryDirectory,json,base)
from inverse_exchange import cut_rows

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.4522')


def terms(j,k):
    data=source()[2]
    out=[[0,0] for _ in range(s.j.N-1)]
    c=Q(0)
    for h,sign in ((j,1),(k,-1)):
        (q,t),_=data[GRID[h]]
        u,z=geometry(q,t)
        assert sum(x*x for x in z)<=s.Q0**2
        e=s.j.conj(u)
        c+=s.j.mul(e,s.j.add(z,s.j.scale(s.C0,-1)))[0]
        a,b,d=s.triple_int(s.j.mul(e,z))
        for m,(x,y) in enumerate(s.powers(z),2):
            s.add_product(out,m-2,x,sign*y,a,sign*b,d*(m+1))
    return out,c


def evaluate(j,k,record,target=LEVEL):
    assert __debug__
    a,b,weights,extra=record
    assert type(a) is type(b) is int and a>=0
    lam,beta=Q(a,UNIT),Q(b,UNIT)
    res,const=terms(j,k)
    D,R=s.D,s.R
    cost=s.ceil((lam*(target-R+s.primitive_tail(R))+abs(beta)*R*s.j.tail(R))*D)
    for n in range(2,s.j.N+1,2):
        f=R**(n+1)/(n+1)
        x,y,d=s.triple_int((lam*f,beta*n*f))
        s.add_product(res,n-2,D,0,x,y,d)
    assert len(weights)==len(dict(weights))
    total=2+lam+abs(beta)
    atoms,_=s.j.triple(Q(0),Q(0))
    for idx,w in weights:
        assert type(idx) is type(w) is int and w>0
        w=Q(w,UNIT)
        kind,z,eta,c=s.selected_row(idx,atoms,extra)
        total+=w
        cost+=s.ceil(c*w*D)
        if kind=='a2':
            b,c,d=s.triple_int(s.j.scale(z,w))
            s.add_product(res,0,D,0,b,c,d)
        else:
            b,c,d=s.triple_int(s.j.scale(eta,w))
            for m,(x,y) in enumerate(s.powers(z),2):
                s.add_product(res,m-2,x,y,b,c,d)
    radius=s.ceil(total)
    err=s.penalty([s.isqrt(x*x+y*y)+1+2*(2*m*radius+len(weights)+8)
                   for m,(x,y) in enumerate(res,2)])
    return const-Q(cost,D)-2*s.primitive_tail(s.Q0)-err,res


def propose(j,k,exe,target=LEVEL,rounds=3):
    res,_=terms(j,k)
    atoms,_=s.j.triple(Q(0),Q(0))
    extra=list(source()[1])
    active={}
    lam=beta=0
    best=None
    for step in range(rounds):
        keys={}
        for i in list(active)+list(range(426+len(extra))):
            keys.setdefault(s.selected_row(i,atoms,extra),i)
        data=[f'{len(keys)+2} {len(res)} 200 .95']
        data.extend(f'{x*100/s.D} {y*100/s.D} {float(b)}' for (x,y),b in zip(res,boxes(),strict=True))
        for i in keys.values():
            feature,cost=row_feature(i,atoms,extra)
            data.append(f'0 {active.get(i,0)*100/UNIT} {float(cost)}')
            data.extend(f'{x/s.D} {y/s.D}' for x,y in feature)
        R=s.R
        for signed,value,cost in ((False,lam,target-R+s.primitive_tail(R)),(True,beta,Q(0))):
            data.append(f'{1000 if signed else 0} {value*100/UNIT} {float(cost)}')
            for n in range(2,s.j.N+1):
                h=float(R**(n+1)/(n+1)) if n%2==0 else 0
                data.append(f'0 {h*n}' if signed else f'{h} 0')
        ans=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
        w=list(map(int,ans.stdout.split()))
        assert len(w)==len(keys)+2 and min(w[:-1])>=0
        lam,beta=w[-2:]
        active={i:v for i,v in zip(keys.values(),w[:-2],strict=True) if v}
        cuts=[]
        weights=[]
        for i,v in active.items():
            if i>=426:
                cuts.append(extra[i-426])
                i=425+len(cuts)
            weights.append([i,v])
        rec=[lam,beta,weights,cuts]
        lb,current=evaluate(j,k,rec,target)
        print(GRID[j],GRID[k],step,float(lb),flush=True)
        if best is None or lb>best[0]:
            best=lb,rec
        if step+1<rounds:
            extra.extend(cut_rows([complex(x/s.D,y/s.D) for x,y in current],.95))
    return best


def generate():
    records={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i,j in [(269,493),(272,490),(269,490),(272,493)]:
            a,b=GRID.index(i),GRID.index(j)
            records[f'{i} {j}']=propose(a,b,exe)[1]
    return records


SPLIT=Q('.45233')
OFFSET=Q('.0175')


def check():
    from inverse_edge_real import prepare,diagonal
    from inverse_edge_pair import interval_passes
    from itertools import combinations_with_replacement
    from functools import cache
    assert __debug__
    p,l=prepare()
    assert len(p)==len(l)==len(GRID) and all(c>SPLIT and 0<w<1 for c,w,_ in l)
    weak=[i for i in range(len(p)) if not interval_passes(p,l,i,SPLIT,OFFSET)]
    assert [GRID[i] for i in weak]==[262,266,267,269,272,487,490,493,495,496]
    prices={(a,a):2*b for a,b in diagonal(SPLIT).items()}
    for pair,rec in json.loads(FILE.read_text()).items():
        j,k=[GRID.index(int(x)) for x in pair.split()]
        assert j<k and (j,k) not in prices
        prices[j,k]=evaluate(j,k,rec,SPLIT)[0]
    assert len(prices)==15

    @cache
    def upper(i,a):
        segment=range(min(i,a),max(i+1,a))
        width=sum(l[k][1] for k in segment)
        if width>1:
            return None
        c=max(l[k][0] for k in segment)
        return SPLIT-OFFSET*l[a][2]+(c-SPLIT)*width**2/2

    witness={}
    for i,j in combinations_with_replacement(weak,2):
        margin,a,b=max((v-upper(i,a)-upper(j,b),a,b)
                       for (a,b),v in prices.items()
                       if upper(i,a) is not None and upper(j,b) is not None)
        assert margin>0
        witness[i,j]=(margin,GRID[a],GRID[b])
    assert len(witness)==55
    print('shifted cross',SPLIT,'margin',float(min(witness.values())[0]),
          'anchors',sorted(set((a,b) for _,a,b in witness.values())),flush=True)


if __name__=='__main__':
    check()
