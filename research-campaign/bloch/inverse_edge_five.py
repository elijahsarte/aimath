"""OpenAI Codex. Test all 828 interior cells against the tighter peak level."""
from inverse_edge_ten import (bridge,advance,interior,Q,WIDTH,included,tiles,
                              cell_lower,score,corners,LEVEL as OLD,SPLIT as EARLIER)
from inverse_edge_peak import LEVEL,SPLIT,check as outer


def floor(p,level,count=0):
    assert __debug__ and OLD<level and EARLIER<SPLIT
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828
    assert len(p)==991 and set(p)=={k for c in cells for k in corners(c)}
    left=[c for c in cells if cell_lower(c,p)<level and score(c,p)<level]
    print('peak residuals',level,len(left),flush=True)
    assert len(left)==count
    for k in sorted({k for c in left for k in corners(c)}):
        p[k]=max(bridge(k,p,axis) for axis in (0,1))
    assert all(cell_lower(c,p)>=level or score(c,p)>=level for c in left)


def extend(p):
    for t,n in (('.45183',4),('.4519',15),('.452',13)):
        floor(p,Q(t),n)
    print('extended interior only',Q('.452'),flush=True)


def check():
    assert OLD<LEVEL<EARLIER<SPLIT
    p=advance(interior())
    floor(p,LEVEL)
    extend(p)
    outer()
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
