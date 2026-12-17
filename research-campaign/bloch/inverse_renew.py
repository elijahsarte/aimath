"""OpenAI Codex. Joint exchange over the remaining critical shifted arcs."""
from inverse_repeated import Q,CHAIN,DATA,FILE,json,price_grid,test,initial,price,refine,pack
from pathlib import Path

KEYS=(54,59,64,246,242,232,128,45)
NEW=Path(__file__).with_suffix('.json')


def base():
    return initial()|json.loads(DATA.read_text())


def generate():
    data=price(base(),KEYS,target=Q('.4525'),rounds=16)
    return {str(i):data[str(i)] for i in KEYS}


def prepared():
    rows=json.loads(NEW.read_text())
    assert __debug__ and set(map(int,rows))==set(KEYS) and rows==pack(rows,CHAIN)
    points=price_grid(CHAIN,base()|json.loads(FILE.read_text())|rows)
    return points,refine(points)


def verify():
    assert __debug__
    p,l=prepared()
    t=Q('.4515')
    offset=Q('.018')
    assert test(p,l,t,t,offset)
    old=price_grid(CHAIN,base()|json.loads(FILE.read_text()))
    assert not test(old,l,t,t,offset)
    print('shifted',t,offset,len(p),flush=True)


if __name__=='__main__':
    verify()
