"""OpenAI Codex. Joint comparison at a common antipodal threshold and target."""
from section_cover import replay, LIFT, tiles, in_strip, Q
from angular_threshold import STRIP_START, strips
from inverse_band import WIDTH, LEVEL, band
from inverse_split import split, samples, rows_from_reflection, refined, OFFSET, test
import coefficient_three


def shifted():
    assert __debug__
    rows=rows_from_reflection(samples())
    assert len(rows)==508 and all(m>=0 for _,row in rows for _,m in row)
    limits=split(refined(rows))
    assert len(limits)==508
    assert test(rows,limits,LIFT,LIFT,OFFSET)
    print('shifted comparison passed',LIFT,flush=True)


def angular():
    assert __debug__ and LIFT<=LEVEL
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162
    weak=replay(0,32,LIFT,interior,target=LIFT,reflected=True)
    print('residual count',len(weak),flush=True)
    for cell in weak:
        print(*map(str,cell),flush=True)
    levels=strips(STRIP_START,threshold=LIFT)
    pieces=sorted((a,b) for p,a,b in levels if p>=LIFT)
    assert len(pieces)==len(levels)==73 and pieces[0][0]==Q('.05') and pieces[-1][1]==Q('.4')
    assert all(a<b for a,b in pieces)
    assert all(b==c for (_,b),(c,_) in zip(pieces,pieces[1:]))
    print('strip passed',LIFT,flush=True)
    band()
    assert len(weak)==10 and all(c[1]<=WIDTH for c in weak)
    print('angular comparison passed',LIFT,flush=True)


if __name__ == '__main__':
    coefficient_three.run()
    shifted()
    angular()
