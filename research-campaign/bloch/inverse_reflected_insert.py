"""OpenAI Codex. Reflected shifted nodes near both active arcs."""
from inverse_forward import Q,CHAIN,NEW,FILE,json,price_grid,test,original,rows_from_reflection
from inverse_reflow import refine,pack
from mirrored_shift import comparisons
from section_derivative_disk import cap
from pathlib import Path

EXTRA=(49,251,244)
DATA=Path(__file__).with_suffix('.json')
BASE=Q('.4515')


def indices():
    grid=rows_from_reflection(range(256))
    extra=[i for i,(_,keys) in enumerate(grid) if set(keys)&set(EXTRA)]
    return tuple(sorted(set(CHAIN)|set(extra)))


def generate():
    data=refine(EXTRA,BASE,10)
    return pack({str(i):data[str(i)] for i in EXTRA},indices())


def limits(points):
    old=comparisons(points)
    out=[]
    for i,(c,w,y) in enumerate(old):
        a,b=sorted((y,old[(i+1)%len(old)][2]))
        grid=[a+(b-a)*j/8 for j in range(9)]
        assert grid[0]==a<b==grid[-1]
        u=max(cap(v,t,Q(round(82+6*t),100)) for v,t in zip(grid,grid[1:]))
        out.append((min(c,u),w,y))
    return out


def prepared():
    rows=json.loads(DATA.read_text())
    assert __debug__ and set(map(int,rows))==set(EXTRA) and rows==pack(rows,indices())
    old=original()|json.loads(FILE.read_text())|json.loads(NEW.read_text())
    points=price_grid(indices(),old|rows)
    return points,limits(points)
