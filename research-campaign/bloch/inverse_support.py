"""OpenAI Codex. Shifted stationarity with extra dual supports."""
from inverse_stationary_gate import Q,FILE,read,source,hint,UNIT,lower,s,TemporaryDirectory,Path,run
import json

TARGET=Q('.44870')


def optimize(i,data,exe):
    extra=data['extra']
    dual,lam,beta=source(i,data)
    active=dict(dual)
    tags=set()
    atoms,_=s.j.triple(Q(0),Q(0))
    for k in list(active)+list(range(426+len(extra))):
        tag=s.selected_row(k,atoms,extra)
        if tag not in tags:
            active.setdefault(k,Q(0))
            tags.add(tag)
    dual=list(active.items())
    best=None
    for rho in (.95,):
        dual,lam,beta=hint(i,dual,lam,beta,extra,exe,rho,180,target=TARGET)
        live=[(k,w) for k,w in dual if w]
        v=lower(i,live,lam,beta,extra,TARGET)
        *_,y=s.geometry(i)[0]
        print(i,len(live),rho,float(lam),float(beta),float(v+Q('.035')*y-TARGET),flush=True)
        if best is None or v>best[0]:
            best=v,[int(lam*UNIT),int(beta*UNIT),[[k,int(w*UNIT)] for k,w in live]]
    return best[1]


def generate(indices):
    data=read('shifted_circle52.json')
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return {str(i):optimize(i,data,exe) for i in indices}



if __name__=='__main__':
    print(json.dumps(generate([246,249,128,54,50,59,45,64,251,244,242,239,235,232]),
                     separators=(',',':')))
