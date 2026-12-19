"""OpenAI Codex. Off-grid antipodal observations above 19/20."""
from inverse_edge_focus import Q,OUT,SPLIT,focus,propose,FILE,point,XS,panel,json,panels,extra
from inverse_edge_452 import AUX
from inverse_edge_half32 import CERT,HIGH
from inverse_edge_strip import FILE as STRIP,V,W

NEW=FILE.with_name('inverse_edge_zenith.json')


def rows():
    return [r for f in (AUX,OUT,STRIP,CERT) for r in json.loads(f.read_text())
            if tuple(r[0]) in {("13/40","19/20"),("3/10","19/20")}
            or (Q(r[0][0])<=XS[2] and Q(r[0][1])==W)
            or Q(r[0][1])==HIGH]


def generate():
    from inverse_arc import TemporaryDirectory,run,Path
    result=[]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        seeds=rows()
        assert len(seeds)==8
        for seed in seeds:
            h=Q(round(focus(seed)*10**8),10**8)
            witness=propose(seed,SPLIT,h,exe)
            result.append([str(h),witness])
            print(seed[0],float(point(witness,SPLIT,h)),flush=True)
    return result


def added(data):
    assert __debug__ and len(data)==8
    p={}
    for h,r in data+json.loads(FILE.read_text()):
        key=tuple(map(Q,r[0]))
        assert key not in p
        p[key]=point(r,SPLIT,Q(h))
    assert len(p)==18
    result={}
    for i,(a,b) in enumerate(zip(XS,XS[1:])):
        result[a,b,V,W]=panel(p,a,b,V,W,SPLIT,n=2)
        pairs=((W,Q(1)),) if i<3 else ((W,HIGH),(HIGH,Q(1)))
        result[a,b,W,Q(1)]=min(panel(p,a,b,x,y,SPLIT,n=2) for x,y in pairs)
    return result


def verify():
    data=json.loads(NEW.read_text())
    for (angle,row),seed in zip(data,rows(),strict=True):
        assert row[0]==seed[0] and row[3][1:]==[0,0]
        assert Q(angle)==Q(round(focus(seed)*10**8),10**8)
    floors=added(data)
    assert len(floors)==10 and min(floors.values())>Q('.45207229')
    print('top panels',float(min(floors.values())),flush=True)
    return floors


if __name__=='__main__':
    verify()
