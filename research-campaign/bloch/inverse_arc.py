"""OpenAI Codex. New upper-right angular prices by derivative disk exchange."""
from inverse_rim import Q,s,R,UNIT,TemporaryDirectory,Path,run,records,score,hint,residual,envelope,interval_lower,json
from inverse_exchange import cut_rows
from inverse_scatter import LEVEL

def improve(key,exe,seed,rounds=3,target=LEVEL):
    extra=list(seed.get('extra',[]))
    best=None
    for n in range(rounds+1):
        seed=hint(key,seed,exe,extra,target=target,rho=.95,rounds=100)
        value=score(seed,target)
        print(*map(str,key),n,float(value),flush=True)
        if best is None or best[0]<value:
            vals=[]
            supports=[]
            for i,w in seed['dual']:
                if i>=426:
                    supports.append(extra[i-426])
                    i=425+len(supports)
                vals.append([i,int(Q(w)*UNIT)])
            best=value,[list(map(str,key)),vals,supports,[int(Q(w)*UNIT) for w in seed['lambda']]]
        if n==rounds:
            break
        res=[complex(x/s.D,y/s.D) for x,y in residual(seed)]
        extra.extend(cut_rows(res,.95))
    return best


def generate(keys,rounds=3,target=LEVEL):
    plain,cond=records()
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return [improve(k,exe,plain.get(k,dict(dual=[])),rounds,target)[1] for k in keys]


def reprice(rows,target=LEVEL):
    out={}
    for key,dual,extra,lam in rows:
        t,v=map(Q,key)
        assert all(type(i) is int and type(w) is int and w>0 for i,w in dual)
        assert len(lam)==3 and all(type(a) is int and a>=0 for a in lam)
        assert [i for i,_ in dual if i>=426]==list(range(426,426+len(extra)))
        assert (t,v) not in out
        row=dict(t=str(t),v=str(v),dual=[[i,str(Q(w,UNIT))] for i,w in dual],extra=extra,
                 **{'lambda':[str(Q(a,UNIT)) for a in lam]})
        out[t,v]=score(row,target)
    return out


def caps(prices):
    for v in sorted({y for t,y in prices}):
        xs=sorted(t for t,y in prices if y==v)
        for a,b in zip(xs,xs[1:]):
            base=interval_lower(prices[a,v],prices[b,v],envelope((a,b,v,v),0),b-a)
            cap=envelope((a,b,v,Q(1)),1)
            print(a,b,v,float(base-cap*(1-v)**2/2),flush=True)


def covers(prices,target=LEVEL):
    result=[]
    for v in sorted({y for t,y in prices}):
        xs=sorted(t for t,y in prices if y==v)
        for a,b in zip(xs,xs[1:]):
            base=interval_lower(prices[a,v],prices[b,v],envelope((a,b,v,v),0),b-a)
            cap=envelope((a,b,v,Q(1)),1)
            if base-cap*(1-v)**2/2>=target:
                result.append((a,b,v,Q(1)))
    return result


def included(c,rectangles):
    left,right,bottom,top=c
    spans=sorted((a,b) for a,b,v,w in rectangles if v<=bottom and top<=w)
    for a,b in spans:
        if a<=left:
            left=max(left,b)
    return right<=left


def exact(filename):
    from inverse_stationary_cover import band,WIDTH,LEVEL as BAND,strip,tiles,in_strip,replay,STRIP_START
    assert __debug__ and LEVEL<=BAND
    band()
    prices=reprice(json.loads(Path(filename).read_text()))
    rectangles=covers(prices)
    residual=strip(LEVEL)
    assert all(included((a,b,STRIP_START,Q(1)),rectangles) for a,b in residual)
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    focus=[c for c in interior if c[1]>WIDTH]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162 and len(focus)==904
    weak=replay(0,32,LEVEL,focus,target=LEVEL)
    todo=[c for c in weak if not included(c,rectangles)]
    print(len(weak),len(todo),flush=True)
    for c in todo:
        print(*map(str,c),flush=True)
    assert not todo
    print('angular passed',LEVEL,flush=True)


def rim_test():
    rows=json.loads(Path(__file__).with_suffix('.json').read_text())
    prices=reprice(rows)
    v=Q('.95')
    assert set(prices)=={(x,v) for x in (Q(3,8),Q(2,5),Q(17,40))}
    assert included((Q(3,8),Q(17,40),v,Q(1)),covers(prices))
    print('rim rectangle passed',LEVEL,flush=True)


if __name__=='__main__':
    rim_test()
    exact(Path(__file__).with_suffix('.json'))
