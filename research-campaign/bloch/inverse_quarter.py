"""OpenAI Codex. Recover the .45 shifted threshold by refining one dual."""
from inverse_arc_cap import refine
from inverse_bisect import Q,FILE,json,CHAIN,price_grid,test,pack

LEVEL=Q(9,20)
OFFSET=Q('.025')
NAME=FILE.with_name('inverse_quarter.json')


def generate():
    from inverse_march import price
    old=json.loads(FILE.with_name('inverse_reflow.json').read_text())
    return {'246':price(old,[246],target=LEVEL,rounds=10)['246']}


def verify():
    assert __debug__
    old=json.loads(FILE.with_name('inverse_reflow.json').read_text())
    previous=old|json.loads(FILE.read_text())
    extra=json.loads(NAME.read_text())
    assert set(extra)=={'246'} and pack(extra,CHAIN)==extra
    points=price_grid(CHAIN,previous|extra)
    limits=refine(points)
    assert test(points,limits,LEVEL,LEVEL,OFFSET)
    assert not test(price_grid(CHAIN,previous),limits,LEVEL,LEVEL,OFFSET)
    print('shifted',LEVEL,OFFSET,len(points),flush=True)


if __name__=='__main__':
    verify()
