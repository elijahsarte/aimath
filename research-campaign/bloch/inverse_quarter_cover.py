"""OpenAI Codex. Reprice all interior cells at the common target 9/20."""
from inverse_quarter import LEVEL,verify as shifted
from inverse_bisect import Q,WIDTH,included,band,tiles,in_strip,replay,rim
from inverse_midline import check as wide
from inverse_lowline import check as narrow

def compare():
    assert __debug__ and LEVEL<=band()
    rectangles=rim(LEVEL)
    cells=sorted(tiles())
    assert len(cells)==len(set(cells))==1512
    residual=[c for c in cells if c[1]>WIDTH and not included(c,rectangles)]
    focus=[c for c in residual if not in_strip(c)]
    strip=[c for c in residual if in_strip(c)]
    assert len(focus)==876 and len(strip)==33
    print('strip',len(strip),flush=True)
    for c in sorted(strip):
        print(*map(str,c),flush=True)
    weak=replay(0,32,LEVEL,focus,target=LEVEL)
    print('weak',len(weak),flush=True)
    for c in weak:
        print(*map(str,c),flush=True)
    assert len(weak)==27
    return strip+weak

def finish(residual):
    assert __debug__ and len(set(residual))==len(residual)==60
    first=wide(LEVEL)
    last=[c for c in residual if not included(c,[first])]
    assert len(last)==4
    second=narrow(LEVEL)
    assert all(included(c,[second]) for c in last)
    print('angular passed',LEVEL,flush=True)


if __name__=='__main__':
    shifted()
    finish(compare())
