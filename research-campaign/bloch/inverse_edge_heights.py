"""OpenAI Codex. Two extra height levels in the final three angular rectangles."""
from inverse_edge_velocity import (Q,FILE,OUT,DATA,json,W,V,XS,reprice,interval_lower,
                                   cap,split,adjusted,rectangles,SPLIT as EARLIER)
from inverse_edge_quadratic import LEVEL as SPLIT,check as shifted
from pathlib import Path

LOW,HIGH=Q(77,80),Q(79,80)
LEVEL=Q('.4518')
CERT=Path(__file__).with_suffix('.json')


def refined(p,a,b,u,v,n):
    assert V<=u<v<=1
    def line(x,y,z):
        if z==1:
            return SPLIT
        coeff=cap((a,b,z,z),0)
        def at(t):
            return (p[a,z]*(b-t)+p[b,z]*(t-a))/(b-a)-coeff*(t-a)*(b-t)/2
        return interval_lower(at(x),at(y),coeff,y-x)
    floors=[]
    for x,y in split(a,b,n):
        k=adjusted(x,y,u,v,(x+y)/2-Q('.12')) if u>=W else cap((x,y,u,v),1)
        floors.append(interval_lower(line(x,y,u),line(x,y,v),k,v-u))
    return min(floors)


def base():
    records=[r for f in (DATA,OUT,FILE) for r in json.loads(f.read_text())
             if Q(r[0][0])>=XS[-3] and Q(r[0][1]) in (V,W)]
    assert len(records)==6
    return records


def generate():
    from inverse_arc import UNIT,TemporaryDirectory,run,improve
    from collections import Counter
    rows=base()
    result=[]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for z,ts in ((HIGH,XS[-3:]),(LOW,XS[-2:])):
            for t in reversed(ts):
                selected=[r for r in rows if Q(r[0][0])==t and (z==LOW or Q(r[0][1])==W)]
                assert len(selected)==(1 if z==HIGH else 2)
                selected.sort(key=lambda r:-Q(r[0][1]))
                cuts=[]
                dual=Counter()
                lam=[0,0,0]
                for key,weights,extra,la in selected:
                    for i,w in weights:
                        if i>=426:
                            cuts.append(extra[i-426])
                            i=425+len(cuts)
                        dual[i]+=w
                    lam=[x+y for x,y in zip(lam,la,strict=True)]
                bonus=(Q(1,4),0,Q(1,4)) if z==HIGH else (0,0,0)
                seed=dict(t=str(t),v=str(z),dual=[[i,str(Q(w,2*UNIT))] for i,w in dual.items()],
                          extra=cuts,**{'lambda':[str(Q(a,2*UNIT)+b) for a,b in zip(lam,bonus)]})
                target=EARLIER if z==HIGH else SPLIT
                result.append(improve((t,z),exe,seed,5 if z==HIGH else 4,target)[1])
    return result


def final(rows):
    assert len(rows)==5
    assert {tuple(map(Q,r[0])) for r in rows}==(
        {(t,LOW) for t in XS[-2:]}|{(t,HIGH) for t in XS[-3:]})
    p=reprice(base()+rows,SPLIT)
    out={}
    for a,b in zip(XS[-3:],XS[-2:]):
        out[a,b,W,Q(1)]=min(refined(p,a,b,u,v,8) for u,v in ((W,HIGH),(HIGH,Q(1))))
    a,b=XS[-2:]
    out[a,b,V,W]=min(refined(p,a,b,u,v,8) for u,v in ((V,LOW),(LOW,W)))
    return out


def check():
    assert __debug__ and LEVEL<EARLIER<SPLIT
    shifted()
    floors=rectangles()
    replacements=final(json.loads(CERT.read_text()))
    assert set(replacements)=={c for c,v in floors.items() if v<LEVEL}
    floors.update(replacements)
    assert len(floors)==32 and min(floors.values())>LEVEL
    print('higher outer',LEVEL,float(min(floors.values())),flush=True)


if __name__=='__main__':
    check()
