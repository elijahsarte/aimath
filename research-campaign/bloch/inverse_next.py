"""OpenAI Codex. Joint target trial at .45025 for shifted angles and the refined rim."""
from inverse_quarter import Q,FILE,json,CHAIN,price_grid,NAME,refine,test
from inverse_bisect import T,V,reprice,covers
from inverse_arc import caps,included
from inverse_rim_refine import verify,XS

LEVEL=Q('.45025')
OFFSET=Q('.026')


def shifted():
    assert __debug__
    old=json.loads(FILE.with_name('inverse_reflow.json').read_text())
    rows=old|json.loads(FILE.read_text())|json.loads(NAME.read_text())
    points=price_grid(CHAIN,rows)
    assert test(points,refine(points),LEVEL,LEVEL,OFFSET)
    print('shifted',LEVEL,OFFSET,flush=True)


def angular_rim():
    rows=json.loads(FILE.with_name('inverse_subarc.json').read_text())
    prices=reprice(rows,LEVEL)
    assert set(prices)=={(t,V) for t in T}
    improved=verify(LEVEL)
    prices[XS[0],V]=improved[XS[0],V]
    caps(prices)
    assert included((Q(3,40),XS[0],V,Q(1)),covers(prices,LEVEL))
    print('full rim passed',LEVEL,flush=True)


if __name__=='__main__':
    shifted()
    angular_rim()
