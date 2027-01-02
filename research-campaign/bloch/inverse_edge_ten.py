"""OpenAI Codex. One extra bridge sweep for the interior at .4518."""
from inverse_edge_corner import (interior,Q,WIDTH,included,tiles,score,cell_lower,corners,
                                 bridge,LEVEL as PREVIOUS,SPLIT as PRIOR_SPLIT)
from inverse_edge_heights import LEVEL,SPLIT,check as outer


def advance(p):
    assert __debug__ and PREVIOUS<PRIOR_SPLIT<LEVEL<SPLIT
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828
    assert len(p)==991 and set(p)=={k for c in cells for k in corners(c)}
    for count in (10,0):
        cells=[c for c in cells if cell_lower(c,p)<LEVEL and score(c,p)<LEVEL]
        print('tighter residuals',len(cells),flush=True)
        assert len(cells)==count
        for k in sorted({k for c in cells for k in corners(c)}):
            p[k]=max(bridge(k,p,axis) for axis in (0,1))
    assert not cells
    return p


def check():
    advance(interior())
    outer()
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
