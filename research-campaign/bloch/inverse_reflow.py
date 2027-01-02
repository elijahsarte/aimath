"""OpenAI Codex. Reoptimize shifted derivative exchanges for the next threshold."""
from inverse_exchange import Q,s,read,Path,FILE,TemporaryDirectory,run,improve,json
from inverse_scatter import price_grid,CHAIN,pack,rows_from_reflection,path
from inverse_support import generate as initial


def refine(indices,target,rounds=10):
    data=read('shifted_circle52.json')
    base=json.loads(FILE.with_name('inverse_scatter.json').read_text())
    extra=[i for i in indices if str(i) not in base]
    if extra:
        base.update({k:[*v,[]] for k,v in initial(extra).items()})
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
    return base


def search(records):
    ids=rows_from_reflection(range(256))
    keep=set(map(int,records))
    indices=[j for j,(_,row) in enumerate(ids)
             if set(row)&keep or j in CHAIN]
    rows=price_grid(indices,records)
    for n in (925,930,935,940,950,960,970,980,990,1000):
        target=Q(44000+n,10**5)
        best=0
        for i in range(0,22):
            end,chain=path(rows,target,Q(i,500))
            best=max(best,end)
            if end==len(rows):
                print(n,i,[indices[j] for j in chain[:-1]],flush=True)
                break
        else:
            print('fail',n,indices[best],ids[indices[best]][1],flush=True)


LEVEL=Q('.4495')
OFFSET=Q('.026')
NODES=(0,30,60,97,112,120,127,134,142,157,194,224,254,269,275,292,331,381,431,470,487,493)


def generate():
    first=refine([246,242,239,54,59,64,249],LEVEL,6)
    add=[45,25,128,232]
    second=refine(add,Q('.450'),7)
    for i in add:
        first[str(i)]=second[str(i)]
    return pack(first,NODES)


def verify():
    from mirrored_shift import comparisons,test
    assert __debug__
    rows=json.loads(Path(__file__).with_suffix('.json').read_text())
    assert rows==pack(rows,NODES)
    points=price_grid(NODES,rows)
    assert test(points,comparisons(points),LEVEL,LEVEL,OFFSET)
    print('shifted passed',LEVEL,OFFSET,len(points),len(rows),flush=True)


if __name__=='__main__':
    verify()
