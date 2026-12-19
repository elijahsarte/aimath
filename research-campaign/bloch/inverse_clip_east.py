"""OpenAI Codex. New disk witnesses on eastern panels."""
from inverse_clip_join import Q,S,FILE,json,reprice,generate,panel,V,BOT
OUT=FILE.with_name('inverse_clip_east.json')
PAIRS=[(Q(a,40),Q(a+1,40)) for a in (12,15,16)]

def keys():
    return sorted({(x,y) for pair in PAIRS for x in pair for y in (BOT,V)})

def propose():
    return generate(keys(),rounds=10,target=S)

def check():
    rows=json.loads(OUT.read_text())
    assert [tuple(map(Q,r[0])) for r in rows]==keys()
    p=reprice(rows,S)
    result={(a,b,BOT,V):panel(p,a,b,BOT,V,S,n=8) for a,b in PAIRS}
    print(list(map(float,result.values())),flush=True)
    return result

from inverse_edge_focus import point,focus,propose as optimize
FOCUS=FILE.with_name('inverse_clip_east_focus.json')

def refine():
    from inverse_arc import TemporaryDirectory,run,Path
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'focus')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        return [[str(h),optimize(row,S,h,exe)] for row in json.loads(OUT.read_text())
                for h in [Q(round(focus(row)*10**8),10**8)]]

def focused():
    rows=json.loads(OUT.read_text())
    assert [tuple(map(Q,r[0])) for r in rows]==keys()
    p=reprice(rows,S)
    for seed,(h,r) in zip(rows,json.loads(FOCUS.read_text()),strict=True):
        assert seed[0]==r[0] and Q(h)==Q(round(focus(seed)*10**8),10**8)
        k=tuple(map(Q,r[0]))
        p[k]=max(p[k],point(r,S,Q(h)))
        print(k,float(p[k]),flush=True)
    result={(a,b,BOT,V):panel(p,a,b,BOT,V,S,n=8) for a,b in PAIRS}
    print(list(map(float,result.values())),flush=True)
    return result

def sweep(p,level):
    from inverse_clip_cells import bridge,corners,tiles,WIDTH,included,cell_lower,score
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828
    assert set(p)=={k for c in cells for k in corners(c)}
    counts=[]
    for i in range(4):
        left=[c for c in cells if cell_lower(c,p)<level and score(c,p)<level]
        counts.append(len(left))
        print('residual',level,len(left),flush=True)
        if not left:break
        for k in sorted({k for c in left for k in corners(c)}):
            p[k]=max(p[k],*(bridge(k,p,axis) for axis in (0,1)))
    return counts,left

def full(p):
    from inverse_clip_panels import panels
    from inverse_clip_join import check as west
    floors=panels(p)
    for group in (west(),focused()):
        assert group.keys()<=floors.keys()
        for c,v in group.items():
            floors[c]=max(v,floors[c])
    assert len(floors)==32 and min(floors.values())>Q('.45234945')
    return floors

if __name__=='__main__':
    from inverse_clip_cells import update,interior
    from inverse_clip_join import lift
    assert __debug__
    p=lift(update(interior()))
    full(p)
    counts,left=sweep(p,Q('.45234945'))
    for c in left: print(tuple(map(str,c)))
