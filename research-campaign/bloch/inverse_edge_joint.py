"""OpenAI Codex. Joint two-threshold check with all 828 core cells."""
from inverse_edge_finish import (Q,json,corners,GROUPS,CASES,NEW,DATA,OUT,RUN,FILE,
                                 EXTRA,EDGE,PATCH,reprice,score,included,T,replay,bridge)
from inverse_recenter_core import tiles,WIDTH,cell_lower
from inverse_edge_split import LEVEL,SPLIT,check as outer


def interior():
    assert __debug__ and T<LEVEL<SPLIT
    p={}
    weak=replay(T,prices=p)
    assert len(p)==991 and len(weak)==87
    assert {c for c,v in weak.items() if v<Q('.451')}==set(CASES)
    rest=[c for c in weak if not included(c,GROUPS)]
    assert len(rest)==53
    files=[NEW,DATA,OUT,RUN,FILE.with_name('inverse_lowline.json'),EXTRA]
    keys={k for c in rest for k in corners(c)}
    for f in files:
        rows=[r for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys]
        for k,v in reprice(rows,T).items():
            p[k]=max(v,p[k])
    for count in (48,10,8):
        rest=[c for c in rest if score(c,p)<T]
        assert len(rest)==count
        for k in sorted({k for c in rest for k in corners(c)}):
            p[k]=max(bridge(k,p,axis) for axis in (0,1))
    for f in [*files,EDGE,PATCH]:
        for k,v in reprice(json.loads(f.read_text()),SPLIT).items():
            if k in p:
                p[k]=max(v,p[k])
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828
    assert set(p)=={k for c in cells for k in corners(c)}
    for count in (74,1,0):
        cells=[c for c in cells if cell_lower(c,p)<LEVEL and score(c,p)<LEVEL]
        print('raised residuals',len(cells),flush=True)
        assert len(cells)==count
        for k in sorted({k for c in cells for k in corners(c)}):
            p[k]=max(bridge(k,p,axis) for axis in (0,1))
    assert not cells


def check():
    interior()
    outer()
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
