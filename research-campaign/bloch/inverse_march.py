"""OpenAI Codex. Reuse derivative disk witnesses for higher shifted projection."""
from inverse_reflow import Q,s,read,Path,FILE,TemporaryDirectory,run,improve,json
from inverse_reflow import NODES,pack,price_grid,rows_from_reflection,path
from mirrored_shift import comparisons,test
from unequal_affine_center import interval_passes

TARGET=Q('.45')

def price(old,indices,target=TARGET,rounds=6):
    data=read('shifted_circle52.json')
    base=dict(old)
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i in indices:
            vals=base[str(i)]
            full=dict(data,extra=data['extra']+vals[3])
            updated=improve(i,vals[:3],full,exe,rounds=rounds,target=target)
            updated[3]=vals[3]+updated[3]
            base[str(i)]=updated
    return pack(base,NODES)


def search(records):
    grid=price_grid(NODES,records)
    limits=comparisons(grid)
    ids=rows_from_reflection(range(256))
    for n in range(950,1021,10):
        target=Q(44000+n,10**5)
        fail=[]
        for k in range(4,41):
            center=Q(k,1000)
            missing=[i for i in range(len(grid)) if not interval_passes(grid,limits,i,target,center)]
            if not missing:
                assert test(grid,limits,target,target,center)
            fail.append((len(missing),k,missing))
        count,k,missing=min(fail)
        print(target,k,count,[(ids[NODES[i]][1],ids[NODES[(i+1)%len(grid)]][1]) for i in missing],flush=True)


def generate():
    start=json.loads(Path(__file__).with_name('inverse_reflow.json').read_text())
    return price(start,[54,59,246,249,242],rounds=9)
