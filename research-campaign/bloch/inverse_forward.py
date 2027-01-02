"""OpenAI Codex. Continue exchange on the shifted chain after the 9/20 comparison."""
from inverse_quarter import Q,FILE,NAME,json,CHAIN,price_grid,refine,test
from inverse_march import price,rows_from_reflection,interval_passes
from pathlib import Path

LEVEL=Q('.451')
INDICES=(54,59,64,246,242,232)
NEW=Path(__file__).with_suffix('.json')


def original():
    return json.loads(FILE.with_name('inverse_reflow.json').read_text())|json.loads(NAME.read_text())


def generate():
    data=price(original(),INDICES,target=LEVEL,rounds=10)
    return {str(i):data[str(i)] for i in INDICES}


def prepared():
    rows=json.loads(NEW.read_text())
    assert set(map(int,rows))==set(INDICES)
    points=price_grid(CHAIN,original()|json.loads(FILE.read_text())|rows)
    return points,refine(points)


def explore():
    points,limits=prepared()
    ids=rows_from_reflection(range(256))
    for m in range(4505,4516):
        v=Q(m,10000)
        choices=[]
        for k in range(-2,46):
            o=Q(k,1000)
            missing=[j for j in range(len(points)) if not interval_passes(points,limits,j,v,o)]
            choices.append((len(missing),k,missing))
        _,k,missing=min(choices)
        if not missing:
            assert test(points,limits,v,v,Q(k,1000))
        print(m,k,[(ids[CHAIN[j]][1],ids[CHAIN[(j+1)%len(points)]][1]) for j in missing],flush=True)


def verify():
    from inverse_scatter import pack
    assert __debug__
    level=Q('.4508')
    offset=Q('.020')
    rows=json.loads(NEW.read_text())
    assert pack(rows,CHAIN)==rows
    points,limits=prepared()
    assert test(points,limits,level,level,offset)
    old=price_grid(CHAIN,original()|json.loads(FILE.read_text()))
    assert not test(old,limits,level,level,offset)
    print('shifted',level,offset,len(points),flush=True)


if __name__=='__main__':
    verify()
