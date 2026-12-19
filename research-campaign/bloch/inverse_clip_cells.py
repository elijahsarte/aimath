"""OpenAI Codex. Reprice all available conditional corners and propagate bridges."""
from inverse_edge_corner import (Q,json,corners,NEW,DATA,OUT,RUN,FILE,EXTRA,
    EDGE,PATCH,CORNER,reprice,score,included,bridge,tiles,WIDTH,cell_lower,interior)
from inverse_clip_panels import panels,S
from inverse_edge_alt import sweep
from inverse_edge_band32 import joined

def update(p):
    assert __debug__ and len(p)==991
    sweep(p)
    for f in (NEW,DATA,OUT,RUN,FILE.with_name('inverse_lowline.json'),EXTRA,EDGE,PATCH,CORNER):
        for k,v in reprice(json.loads(f.read_text()),S).items():
            if k in p:p[k]=max(v,p[k])
    print('joined',sorted(map(float,joined(p,S).values())),flush=True)
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828
    assert set(p)=={k for c in cells for k in corners(c)}
    for count in (25,3,3,3):
        left=[c for c in cells if cell_lower(c,p)<Q('.4521') and score(c,p)<Q('.4521')]
        print('left',len(left),flush=True)
        assert len(left)==count
        for k in sorted({k for c in left for k in corners(c)}):
            p[k]=max(p[k],*(bridge(k,p,axis) for axis in (0,1)))
    level=Q('.45207031')
    assert all(cell_lower(c,p)>=level or score(c,p)>=level for c in cells)
    assert min(panels(p).values())>Q('.45217')
    print('angular',level,flush=True)
    return p

if __name__=='__main__':
    from inverse_clip import test,prepare
    assert __debug__ and Q('.45275855')>S
    assert test(*prepare(),Q('.45275855'),Q('.02004666'))>Q('.0013351')
    update(interior())
