"""OpenAI Codex. Re-optimize strip prices at the high shifted endpoint."""
from inverse_angular_run import Q,Path,DATA,json,trial,V,generate
from inverse_arc import improve,TemporaryDirectory,run,UNIT
FROM=Q('.4525')
LEVEL=Q('.4515')
OUT=Path(__file__).with_suffix('.json')


def refine(rows,rounds):
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(OUT.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for key,dual,extra,lam in rows:
            t,v=map(Q,key)
            seed=dict(t=str(t),v=str(v),dual=[[i,str(Q(w,UNIT))] for i,w in dual],extra=extra,
                      **{'lambda':[str(Q(a,UNIT)) for a in lam]})
            yield improve((t,v),exe,seed,rounds,FROM)[1]


def initial():
    return generate([(Q(j,40),Q(k,20)) for j,k in ((4,16),(11,18),(15,18),(17,18))],
                    rounds=5,target=FROM)


def proposals():
    old=json.loads(OUT.with_name('inverse_subarc.json').read_text())
    old=[r for r in old if Q(r[0][0])*40 in (10,11,12)]
    old+=json.loads(OUT.with_name('inverse_rim_refine.json').read_text())
    return list(refine(old,9))


def check(target=Q('.451')):
    from inverse_angular_run import band
    assert __debug__ and target<=band()
    rows=json.loads(OUT.read_text())
    assert {tuple(map(Q,r[0])) for r in rows}==(
        {(Q(j,40),Q(k,20)) for j,k in ((4,16),(11,18),(15,18),(17,18))}|
        {(Q(j,40),V) for j in (10,11,12,14,15,16,17)})
    floors=list(trial(target,json.loads(DATA.read_text())+rows))
    assert target==Q('.451') and len(floors)==14
    assert [j for j,v in enumerate(floors) if v<target]==[10,11,12]
    from inverse_slope_finish import levels,corners,cap,interval_lower
    from inverse_bisect import reprice
    cells,p=levels(target)
    p.update(reprice(json.loads(DATA.read_text())+rows,target))
    for j,c in enumerate(cells[10:13],14):
        a,b,d,e=c
        assert c==(Q(j,40),Q(j+1,40),Q('.9'),V)
        x,y,z,w=[p[k] for k in corners(c)]
        lo=interval_lower(x,z,cap((a,b,d,d),0),b-a)
        hi=interval_lower(y,w,cap((a,b,e,e),0),b-a)
        assert interval_lower(lo,hi,cap(c,1),e-d)>=target
    from inverse_top_strip import test
    middle,top=zip(*test(target))
    assert len(top)==3 and min(middle)>=target and top[0]>=target>max(top[1:])
    from inverse_coherent import check as final
    result=list(final(target))
    assert len(result)==2 and min(result)>=target
    print('upper angular strips',target,flush=True)


if __name__=='__main__':
    check()
