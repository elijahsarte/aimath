"""OpenAI Codex. Insert a single new sample and its reflection."""
from inverse_reflow import Q, Path, json, NODES, rows_from_reflection, refine, pack, price_grid
from mirrored_shift import comparisons,test
from inverse_arc import covers,included,reprice
from inverse_subarc import V,T
from inverse_anchor import verify as band
from inverse_stationary_cover import WIDTH,tiles,in_strip,replay

LEVEL=Q('.4497')
OFFSET=Q('.02')
FILE=Path(__file__).with_suffix('.json')
CHAIN=tuple(sorted((*NODES,80,174)))


def generate():
    rows=refine([35],Q('.45'),7)
    return pack({'35':rows['35']},CHAIN)


def shifted():
    assert __debug__
    ids=rows_from_reflection(range(256))
    assert [j for j,(_,row) in enumerate(ids) if 35 in row]==[80,174]
    old=json.loads(FILE.with_name('inverse_reflow.json').read_text())
    rows=json.loads(FILE.read_text())
    assert set(rows)=={'35'} and rows==pack(rows,CHAIN)
    points=price_grid(CHAIN,old|rows)
    assert test(points,comparisons(points),LEVEL,LEVEL,OFFSET)
    print('shifted',LEVEL,OFFSET,len(points),flush=True)


def rim(target):
    rows=sum((json.loads(FILE.with_name('inverse_'+name+'.json').read_text())
              for name in ('arc','subarc')),[])
    prices=reprice(rows,target)
    assert set(prices)=={(t,V) for t in T+[Q(3,8),Q(2,5),Q(17,40)]}
    rectangles=covers(prices,target)
    print('rim intervals',len(rectangles),flush=True)
    return rectangles


def angular(target=LEVEL):
    assert __debug__ and target<=band()
    rectangles=rim(target)
    cells=sorted(tiles())
    focus=[c for c in cells if c[1]>WIDTH and not included(c,rectangles)]
    assert len(cells)==len(set(cells))==1512 and not any(map(in_strip,focus))
    print('remaining interior',len(focus),flush=True)
    weak=replay(0,32,target,focus,target=target)
    for c in weak:
        print(*map(str,c),flush=True)
    return weak


if __name__=='__main__':
    shifted()
    from inverse_midline import check
    residual=angular()
    assert len(residual)==15
    extra=check(LEVEL)
    assert all(included(c,[extra]) for c in residual)
    print('angular',LEVEL,flush=True)
