"""OpenAI Codex. Exchange at the three remaining interior cells."""
from inverse_clip_cells import Q,S,corners,json,FILE,reprice,score
from inverse_arc import generate
OUT=FILE.with_name('inverse_clip_three.json')
CASES=[tuple(map(Q,s.split())) for s in (
    '13/40 53/160 7/8 9/10','53/160 27/80 7/8 9/10',
    '19/40 39/80 41/80 21/40')]

def keys():
    return sorted({k for c in CASES for k in corners(c)})

def propose():
    return generate(keys(),rounds=8,target=S)

def check(p):
    rows=json.loads(OUT.read_text())
    assert [tuple(map(Q,r[0])) for r in rows]==keys()
    for k,v in reprice(rows,S).items():
        p[k]=max(p[k],v)
    print(list(map(float,[score(c,p) for c in CASES])))
    assert min(score(c,p) for c in CASES)>Q('.45329748')

def trial(p):
    from inverse_clip_cells import WIDTH,tiles,included,cell_lower,bridge
    check(p)
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==828 and all(cell_lower(c,p)>=Q('.4521') or score(c,p)>=Q('.4521') for c in cells)
    level=Q('.45217')
    for count in (18,2,0):
        left=[c for c in cells if cell_lower(c,p)<level and score(c,p)<level]
        print(len(left),flush=True)
        assert len(left)==count
        for k in sorted({k for c in left for k in corners(c)}):
            p[k]=max(p[k],*(bridge(k,p,axis) for axis in (0,1)))
    assert not left
    print("interior",level,flush=True)

if __name__=='__main__':
    from inverse_clip_cells import update,interior
    assert __debug__
    trial(update(interior()))
