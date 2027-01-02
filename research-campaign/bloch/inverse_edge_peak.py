"""OpenAI Codex. Quarter-step secants adjacent to the antipodal edge."""
from inverse_edge_heights import (Q,Path,HIGH,LOW,W,V,XS,CERT,base,adjusted,
                                  cap,split,reprice,json,rectangles,interval_lower)
from inverse_edge_spline import LEVEL as SPLIT,check as shifted

PEAK=Q(159,160)
LEVEL=Q('.451805')
NEW=Path(__file__).with_suffix('.json')


def generate():
    from inverse_arc import UNIT,TemporaryDirectory,run,improve
    rows=json.loads(CERT.read_text())
    result=[]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(NEW.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for t in reversed(XS[-3:]):
            _,ws,cuts,lam=next(r for r in rows if tuple(map(Q,r[0]))==(t,HIGH))
            seed=dict(t=str(t),v=str(PEAK),dual=[[i,str(Q(w,2*UNIT))] for i,w in ws],
                      extra=cuts,**{'lambda':[str(Q(a,2*UNIT)+b) for a,b in
                                              zip(lam,(Q(1,4),0,Q(1,4)),strict=True)]})
            result.append(improve((t,PEAK),exe,seed,6,SPLIT)[1])
    return result


def refined(p,a,b,u,v,n=8,*,split_value=SPLIT):
    assert V<=u<v<=1
    def line(x,y,z):
        if z==1:
            return split_value
        coeff=cap((a,b,z,z),0)
        def at(t):
            return (p[a,z]*(b-t)+p[b,z]*(t-a))/(b-a)-coeff*(t-a)*(b-t)/2
        return interval_lower(at(x),at(y),coeff,y-x)
    floors=[]
    for x,y in split(a,b,n):
        k=adjusted(x,y,u,v,(x+y)/2-Q('.12')) if u>=W else cap((x,y,u,v),1)
        floors.append(interval_lower(line(x,y,u),line(x,y,v),k,v-u))
    return min(floors)


def patch(rows,*,split_value=SPLIT):
    assert len(rows)==3 and {tuple(map(Q,r[0])) for r in rows}=={(t,PEAK) for t in XS[-3:]}
    prev=json.loads(CERT.read_text())
    assert len(prev)==5
    p=reprice(base()+prev+rows,split_value)
    floors={}
    for a,b in zip(XS[-3:],XS[-2:]):
        parts=[refined(p,a,b,u,v,split_value=split_value) for u,v in ((W,HIGH),(HIGH,PEAK),(PEAK,Q(1)))]
        print(a,b,*map(float,parts),flush=True)
        floors[a,b,W,Q(1)]=min(parts)
    a,b=XS[-2:]
    floors[a,b,V,W]=min(refined(p,a,b,u,v,split_value=split_value) for u,v in ((V,LOW),(LOW,W)))
    return floors


def check():
    assert __debug__ and LEVEL<SPLIT
    shifted()
    floors=rectangles()
    more=patch(json.loads(NEW.read_text()))
    assert set(more)=={c for c,v in floors.items() if v<LEVEL}
    floors.update(more)
    assert len(floors)==32 and min(floors.values())>LEVEL
    print('outer',LEVEL,float(min(floors.values())),flush=True)


if __name__=='__main__':
    check()
