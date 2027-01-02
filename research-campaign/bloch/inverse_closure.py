"""OpenAI Codex. Angular replay at the threshold of inverse_reflow."""
from inverse_reflow import LEVEL,Q
from inverse_arc import included
from inverse_subarc import check
from inverse_stationary_cover import WIDTH,strip,tiles,in_strip,replay
from inverse_anchor import verify
from inverse_angular import STRIP_START


def compare():
    assert __debug__ and LEVEL<=verify()
    rectangles=check()
    residual=strip(LEVEL)
    unhandled=[(a,b,STRIP_START,Q(1)) for a,b in residual
               if not included((a,b,STRIP_START,Q(1)),rectangles)]
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    focus=[c for c in interior if c[1]>WIDTH]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162 and len(focus)==904
    weak=replay(0,32,LEVEL,focus,target=LEVEL)
    todo=unhandled+[c for c in weak if not included(c,rectangles)]
    print(len(unhandled),len(weak),len(todo),flush=True)
    for c in todo:
        print(*map(str,c),flush=True)
    return todo


if __name__=='__main__':
    assert __debug__ and not compare()
    print('angular passed',LEVEL,flush=True)
