"""OpenAI Codex. Insert four reflected pairs into the shifted comparison."""
from inverse_edge_hot import Q,HOT,original,price_grid,CHAIN,pack,json,Path,interval_passes
from inverse_edge_monotone import cap,jet
from mirrored_shift import comparisons
from inverse_exchange import improve,TemporaryDirectory,run,read
from collections import Counter

NEW=Path(__file__).with_suffix('.json')
NODES=tuple(sorted((*CHAIN,124,130,262,500,266,496,272,490)))

def joint(row1,row2,ratio=Q(1,2)):
    data=read('shifted_circle52.json')
    n=426+len(data['extra'])
    active=Counter()
    cuts=[]
    a=b=0
    for w,row in ((ratio,row1),(1-ratio,row2)):
        a+=row[0]*w
        b+=row[1]*w
        for i,u in row[2]:
            if i>=n:
                cuts.append(row[3][i-n])
                i=n+len(cuts)-1
            active[i]+=w*u
    return [round(a),round(b),[[i,round(u)] for i,u in active.items() if round(u)],cuts]


def generate():
    rows=json.loads(HOT.read_text())
    data=read('shifted_circle52.json')
    seeds={62:joint(rows["59"],rows["64"],Q(2,5)),131:rows['128'],
           248:rows['246'],244:rows['246']}
    out={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(HOT.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i,seed in seeds.items():
            full=dict(data,extra=data['extra']+seed[3])
            updated=improve(i,seed[:3],full,exe,rounds=7,target=Q('.452'))
            updated[3]=seed[3]+updated[3]
            out[str(i)]=updated
    return pack(out,NODES)


def prepare():
    data=json.loads(NEW.read_text())
    assert __debug__ and set(map(int,data))=={62,131,248,244} and data==pack(data,NODES)
    rows=original()|json.loads(HOT.read_text())|data
    p=price_grid(NODES,rows)
    l=comparisons(p)
    assert len(p)==len(l)==32
    for i,(c,w,y) in enumerate(l):
        a,b=sorted((y,l[(i+1)%len(p)][2]))
        assert a<b and a*b>=0
        r=Q(round(834126+50000*b),10**6)
        if all(jet(a+(b-a)*j/6,a+(b-a)*(j+1)/6,r).d.a>0 for j in range(6)):
            top=cap(b,b,r)
            assert jet(b,b,r).x.a==top==jet(b,b,r).x.b
            l[i]=min(c,top),w,y
    return p,l


LEVEL=Q('.4519689174')
OFFSET=Q('.0166944722')


def check():
    p,l=prepare()
    assert all(c>LEVEL and 0<w<1 for c,w,_ in l)
    assert all(interval_passes(p,l,i,LEVEL,OFFSET) for i in range(32))
    print('extended shifted',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
