"""OpenAI Codex. Rule out two simultaneous shifted-circle failures by residual cancellation."""
from functools import lru_cache
from itertools import combinations_with_replacement
from inverse_edge_reprice import (Q,old,BOOST,json,GRID,prepare,read,interval_passes,
                                   LEVEL as OLD,OFFSET)
from inverse_stationary import s,objective
from inverse_stationary_gate import UNIT
from mirrored_shift import geometry,rows_from_reflection,THRESHOLD

@lru_cache(None)
def source():
    rows=old()|json.loads(BOOST.read_text())
    return rows,read('shifted_circle52.json')['extra'],rows_from_reflection(range(256))


@lru_cache(None)
def pieces(j):
    rows,base,grid=source()
    (q,t),ids=grid[GRID[j]]
    assert len(set(ids))==1
    i=ids[0]
    a,b,ws,extra=rows[str(i)]
    assert type(a) is type(b) is int and a>=0
    lam,beta=Q(a,UNIT),Q(b,UNIT)
    u,_=s.geometry(i)
    v,_=geometry(q,t)
    mirror=u!=v
    assert not mirror or v==(-u[0],u[1])
    res,const=objective(i)
    R,D=s.R,s.D
    cost=s.ceil((lam*(THRESHOLD-R+s.primitive_tail(R))+abs(beta)*R*s.j.tail(R))*D)
    for k in range(2,s.j.N+1,2):
        f=R**(k+1)/(k+1)
        a,b,d=s.triple_int((lam*f,beta*k*f))
        s.add_product(res,k-2,D,0,a,b,d)
    atoms,_=s.j.triple(Q(0),Q(0))
    total=1+lam+abs(beta)
    assert len(dict(ws))==len(ws)
    for idx,val in ws:
        assert type(idx) is type(val) is int and val>0
        w=Q(val,UNIT)
        kind,z,eta,rhs=s.selected_row(idx,atoms,base+extra)
        cost+=s.ceil(w*rhs*D)
        total+=w
        if kind=='a2':
            a,b,d=s.triple_int(s.j.scale(z,w))
            s.add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=s.triple_int(s.j.scale(eta,w))
            for k,(x,y) in enumerate(s.powers(z),2):
                s.add_product(res,k-2,x,y,a,b,d)
    W=s.ceil(total)
    terms=[]
    for k,(x,y) in enumerate(res,2):
        if mirror:
            x,y=(-1)**k*x,(-1)**(k+1)*y
        terms.append((x,y,2*(2*k*W+len(ws)+5)))
    return const-Q(cost,D)-s.primitive_tail(s.Q0),lam,terms


@lru_cache(None)
def support(j,k):
    a,lam,r=pieces(j)
    b,mu,t=pieces(k)
    err=s.penalty([s.isqrt((x+u)**2+(y-v)**2)+1+l+h
                   for (x,y,l),(u,v,h) in zip(r,t,strict=True)])
    return a+b-err,lam+mu


def price(p,j,target):
    return max(v-m*(target-THRESHOLD) for v,m in p[j][1])


def gaps(p,l,target,off):
    result={}
    for i in range(len(p)):
        if interval_passes(p,l,i,target,off):
            continue
        def passes(h):
            bumped=[(z,[(v+h,m) for v,m in row]) for z,row in p]
            return interval_passes(bumped,l,i,target,off)
        lo,hi=0,10**8
        assert passes(Q(hi,10**10))
        while lo+1<hi:
            mid=(lo+hi)//2
            if passes(Q(mid,10**10)):
                hi=mid
            else:
                lo=mid
        increment=Q(hi,10**10)
        assert passes(increment)
        for j in (i,(i+1)%len(p)):
            result[j]=max(result.get(j,0),increment)
    return result


def margin(p,l,target,off):
    assert __debug__ and all(c>target and 0<w<1 for c,w,_ in l)
    needed=gaps(p,l,target,off)
    if not needed:
        return []
    table=[]
    for j,k in combinations_with_replacement(needed,2):
        value,weight=support(j,k)
        gain=value-weight*(target-THRESHOLD)-price(p,j,target)-price(p,k,target)
        table.append((gain-needed[j]-needed[k],GRID[j],GRID[k],gain))
    return sorted(table)



LEVEL=Q('.452075')


def check():
    p,l=prepare()
    table=margin(p,l,LEVEL,OFFSET)
    assert len(table)==28 and table[0][0]>Q('.00000461')
    print('opposite shifts',LEVEL,OFFSET,'minimum surplus',float(table[0][0]),flush=True)


if __name__=='__main__':
    check()
