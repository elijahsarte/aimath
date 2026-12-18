"""OpenAI Codex. Replay angular cells beyond the single-anchor band."""
from inverse_band import band, WIDTH, LEVEL
from inverse_angular import strips, STRIP_START, replay, tiles, in_strip, Q
from inverse_center import TARGET


def cover():
    assert __debug__ and TARGET<LEVEL
    band()
    levels=strips(STRIP_START,threshold=TARGET)
    pieces=sorted((a,b) for p,a,b in levels if p>=TARGET)
    assert len(pieces)==len(levels)==73
    assert pieces[0][0]==Q('.05') and pieces[-1][1]==Q('.4')
    assert all(a<b for a,b in pieces)
    assert all(b==c for (_,b),(c,_) in zip(pieces,pieces[1:]))
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    focus=[c for c in interior if c[1]>WIDTH]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162 and len(focus)==904
    weak=replay(0,32,TARGET,focus,target=TARGET)
    for cell in weak:
        print(*map(str,cell),flush=True)
    assert not weak
    print('angular passed',TARGET,flush=True)


if __name__=='__main__':
    cover()
