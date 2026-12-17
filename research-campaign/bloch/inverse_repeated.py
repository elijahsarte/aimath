"""OpenAI Codex. Retain 24 original arcs while refining four dual rows jointly."""
from inverse_forward import Q,CHAIN,NEW,FILE,json,price_grid,test,original,price,refine
from inverse_scatter import pack
from pathlib import Path

EXTRA=(45,54,246,128)
DATA=Path(__file__).with_suffix('.json')
BASE=Q('.4515')


def initial():
    return original()|json.loads(NEW.read_text())


def generate():
    data=price(initial(),EXTRA,target=BASE,rounds=12)
    return {str(i):data[str(i)] for i in EXTRA}


def prepared():
    rows=json.loads(DATA.read_text())
    assert __debug__ and set(map(int,rows))==set(EXTRA) and rows==pack(rows,CHAIN)
    points=price_grid(CHAIN,initial()|json.loads(FILE.read_text())|rows)
    return points,refine(points)


def verify():
    assert __debug__
    p,l=prepared()
    t=Q('.4513')
    offset=Q('.020')
    assert test(p,l,t,t,offset)
    old=price_grid(CHAIN,initial()|json.loads(FILE.read_text()))
    assert not test(old,l,t,t,offset)
    print('shifted',t,offset,len(p),flush=True)


if __name__=='__main__':
    verify()
