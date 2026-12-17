"""OpenAI Codex. Additional upper edge prices for the reflow threshold."""
from inverse_reflow import LEVEL,Q,Path,json
from inverse_arc import generate,reprice,covers,caps,included

V=Q(19,20)
T=[Q(i,40) for i in (*range(3,9),*range(10,15))]
FILE=Path(__file__).with_suffix('.json')


def propose():
    out=generate([(t,V) for t in T],rounds=2,target=LEVEL)
    with FILE.open('x') as stream:
        json.dump(out,stream,separators=(',',':'))
        stream.write('\n')


def check():
    assert __debug__
    orders=json.loads(Path(__file__).with_name('inverse_arc.json').read_text())
    orders+=json.loads(FILE.read_text())
    prices=reprice(orders,LEVEL)
    assert set(prices)=={(t,V) for t in T+[Q(3,8),Q(2,5),Q(17,40)]}
    caps(prices)
    rectangles=covers(prices,LEVEL)
    print('rectangles',rectangles,flush=True)
    return rectangles


if __name__=='__main__':
    rectangles=check()
    assert included((Q(1,4),Q(17,40),V,Q(1)),rectangles)
    assert included((Q(3,40),Q(1,5),V,Q(1)),rectangles)
