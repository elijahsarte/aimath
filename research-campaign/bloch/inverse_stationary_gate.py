"""OpenAI Codex. Sparse reflected interpolation after stationary sample optimization."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json
from inverse_stationary import Q, s, hint, lower
from angular_shift import read
from mirrored_shift import rows_from_reflection
from inverse_split import samples
from mirrored_shift import comparisons, test

UNIT=10**14
FILE=Path(__file__).with_suffix('.json')


def source(i,data):
    record=data['records'][i]
    assert record['i']==i
    return [(k,Q(w)) for k,w in record['dual']],Q(record['lambda']),Q(0)


def witness(i,data,exe):
    dual,lam,beta=source(i,data)
    extra=data['extra']
    dual,lam,beta=hint(i,dual,lam,beta,extra,exe,.95,160)
    values=[lam,beta]+[v for _,v in dual]
    assert all((v*UNIT).denominator==1 for v in values)
    return [int(v*UNIT) for v in values]


def replay(i,data,values):
    assert all(type(x) is int for x in values)
    lam,beta,*weights=(Q(w,UNIT) for w in values)
    old,_,_=source(i,data)
    dual=[(k,v) for (k,_),v in zip(old,weights,strict=True) if v]
    return lower(i,dual,lam,beta,data['extra'],s.THRESHOLD),lam


def search(indices):
    data=read('shifted_circle52.json')
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        result={}
        for i in indices:
            values=witness(i,data,exe)
            level,lam=replay(i,data,values)
            print(i,float(lam),float(level-lam*(Q('.44861')-s.THRESHOLD)),flush=True)
            result[str(i)]=values
        return result


def rows_for(records):
    prices=samples()
    data=read('shifted_circle52.json')
    for k,vals in records.items():
        i=int(k)
        assert 0<=i<len(prices)
        prices[i]=replay(i,data,vals)
    return rows_from_reflection(prices)


def path(rows,target,offset):
    # Reachability over endpoints with no jumps across quadrant boundaries.
    from mirrored_shift import geometry
    from functools import lru_cache
    n=len(rows)
    @lru_cache(None)
    def point(i):
        (q,t),r=rows[i%n]
        if i==n:
            q=4
        u,z=geometry(q%4,t)
        val=max(v-m*(target-s.THRESHOLD) for v,m in r)+offset*u[1]
        q2=sum(x*x for x in z)
        return q,t,val,q2

    @lru_cache(None)
    def curvature(q2):
        caps=[]
        for i in range(152,190,2):
            b=Q(i,200)
            k=b/((1-b*b)*(b*b-q2))
            caps.append(s.S*s.S*k+1/(4*k*(1-b*b)**2))
        return min(caps)

    prev={0:None}
    for i in range(1,n+1):
        q,t,p,z=point(i)
        if p<target:
            continue
        for j in range(max(0,i-22),i):
            if j not in prev:
                continue
            a,b,r,w=point(j)
            if a!=q and not (q==a+1 and t==0):
                continue
            x=((t if q==a else Q(1))-b)/(1+(t if q==a else Q(1))*b)
            width=2*(x-x**3/3+x**5/5)
            c=curvature(max(z,w))
            if min(p,r)<target or width>=1:
                continue
            u,v=[2*(y-target)/(c-target) for y in (p,r)]
            if max(0,width*width-u-v)**2<=4*u*v:
                prev[i]=j
                break
    chain=[]
    end=max(prev)
    cur=end
    while cur is not None:
        chain.append(cur)
        cur=prev[cur]
    chain.reverse()
    if end==n:
        reduced=[rows[i] for i in chain[:-1]]
        assert test(reduced,comparisons(reduced),target,target,offset)
    return end,chain


def reduced(records):
    raw=rows_for(records)
    return [(point,[(Q(v*10**15//1,10**15),m) for v,m in row]) for point,row in raw]


CHAIN=(0,2,24,46,68,90,112,127,142,157,166,188,210,232,254,255,269,277,293,315,
       337,359,381,402,424,446,468,485,493,501)
LEVEL=Q('.44862')
OFFSET=Q('.045')


def verify():
    assert __debug__
    assert s.GRID==64 and s.R==s.S==Q('.59')
    assert s.A0==(0,Q('.1375')) and s.C0==(0,Q('.151'))
    assert s.THRESHOLD==Q('.4485705')
    records=json.loads(FILE.read_text())
    assert set(records)=={'54','246'}
    data=read('shifted_circle52.json')
    assert data['grid']==64 and [r['i'] for r in data['records']]==list(range(256))
    grid=rows_from_reflection(range(256))
    assert len(grid)==508 and CHAIN==tuple(sorted(set(CHAIN))) and CHAIN[0]==0
    prices={}
    selected=[]
    for j in CHAIN:
        point,indices=grid[j]
        for i in indices:
            if i in prices:
                continue
            if str(i) in records:
                prices[i]=replay(i,data,records[str(i)])
            else:
                r=data['records'][i]
                prices[i]=s.lower(r,data['extra']),Q(r['lambda'])
        selected.append((point,[prices[i] for i in indices]))
    assert {54,246}<=prices.keys() and all(m>=0 for v,m in prices.values())
    bounds=comparisons(selected)
    assert test(selected,bounds,LEVEL,LEVEL,OFFSET)
    print('shifted passed',len(selected),len(prices),LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    verify()
