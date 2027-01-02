"""OpenAI Codex. Reprice the exterior with the paired-circle split."""
from inverse_edge_452 import (Q,rectangles,patch,NEW,json,joined,part,repair,
                                interior,extend,advance,SPLIT as EARLIER)
from inverse_edge_boxes import LEVEL as SPLIT,check as shifted
from inverse_edge_five import floor


def panels(p):
    assert __debug__ and EARLIER<SPLIT
    shifted()
    floors=rectangles(split_value=SPLIT)
    for extra in (patch(json.loads(NEW.read_text()),split_value=SPLIT),
                  joined(p,SPLIT),part(SPLIT),repair(SPLIT)):
        assert extra.keys()<=floors.keys()
        for c,v in extra.items():
            floors[c]=max(floors[c],v)
    assert len(floors)==32
    for c,v in sorted(floors.items(),key=lambda z:z[1])[:8]:
        print('panel',tuple(map(str,c)),float(v),flush=True)
    return floors


def outer(p):
    return min(panels(p).values())


def sweep(p):
    extend(advance(p))
    for t,n in (('.45201',2),('.45202',4),('.45203',2),('.45205',4)):
        floor(p,Q(t),count=n)


LEVEL=Q('.4520219')


def check():
    assert __debug__ and LEVEL<=Q('.45205')<SPLIT
    p=interior()
    assert outer(p)>LEVEL
    sweep(p)
    print("joint conditional",LEVEL,"antipodal threshold",SPLIT,flush=True)


if __name__=='__main__':
    check()
