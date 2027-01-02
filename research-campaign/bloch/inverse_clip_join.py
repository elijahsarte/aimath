"""OpenAI Codex. Refresh the two western joined rectangles."""
from inverse_clip_cells import Q,S,FILE,json,reprice
from inverse_arc import generate
from inverse_edge_band32 import panel,V

XS=(Q(1,5),Q(1,4),Q(11,40))
BOT=Q('.9')
OUT=FILE.with_name('inverse_clip_join.json')

def keys():
    return [(x,y) for x in XS for y in (BOT,V)]

def propose():
    return generate(keys(),rounds=9,target=S)

def check():
    rows=json.loads(OUT.read_text())
    assert [tuple(map(Q,r[0])) for r in rows]==keys()
    p=reprice(rows,S)
    result={(a,b,BOT,V):panel(p,a,b,BOT,V,S,n=8) for a,b in zip(XS,XS[1:])}
    print(list(map(float,result.values())))
    return result

def lift(p):
    from inverse_clip_three import trial
    from inverse_clip_cells import bridge,corners,tiles,WIDTH,included,cell_lower,score
    trial(p)
    fresh=check()
    assert min(fresh.values())>Q('.45314906')
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==828
    level=Q('.45224453')
    for count in (18,0):
        left=[c for c in cells if cell_lower(c,p)<level and score(c,p)<level]
        print('residual',len(left),flush=True)
        assert len(left)==count
        for k in sorted({k for c in left for k in corners(c)}):
            p[k]=max(p[k],*(bridge(k,p,axis) for axis in (0,1)))
    assert not left
    return p

if __name__=='__main__':
    from inverse_clip_cells import update,interior
    assert __debug__
    from inverse_clip_panels import panels
    p=lift(update(interior()))
    floors=panels(p)
    fresh=check()
    assert fresh.keys()<=floors.keys()
    floors.update(fresh)
    assert min(floors.values())>Q(".45224453")
