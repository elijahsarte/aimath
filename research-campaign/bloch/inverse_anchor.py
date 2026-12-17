"""OpenAI Codex. Exchange at the single band anchor and its complementary reflection."""
from inverse_arc import Q,generate,reprice,json,Path
from inverse_band import WIDTH,vertical_factor,fourth_cap,constants,interval_lower

LEVEL=Q('.452546')
A=WIDTH
D=Q(1,2)

def cap(rows,target=LEVEL):
    assert __debug__
    constants()
    price=reprice(rows,target)
    assert set(price)=={(A,D)}
    B=price[A,D]
    C=vertical_factor(A)
    K=fourth_cap(A,D,D)
    gain=(B-target)/A**2-K*A*A/24
    cutoff=B-A*A*(K*A*A/24+C/8)
    print('anchor',A,D,'gap floor in trillionths',(cutoff-target)*10**12//1,flush=True)
    if cutoff>=target:
        assert interval_lower(gain,gain,C,2*D)>=0
        assert interval_lower(gain,Q(0),C,1-D)==0
    return cutoff

def search():
    rows=generate([(A,D)],rounds=5,target=Q('.450'))
    for v in [Q('.4495'),Q('.450'),Q('.451'),Q('.452')]:
        cap(rows,v)
    with Path(__file__).with_suffix('.json').open('x') as out:
        json.dump(rows,out,separators=(',',':'))
        out.write('\n')

def verify():
    rows=json.loads(Path(__file__).with_suffix('.json').read_text())
    slope=1-sum(rows[0][3])/Q(10**14)
    assert slope==Q(31875060749671,10**14)
    margin=cap(rows)-LEVEL
    grid=10**12
    top=LEVEL+Q(margin*grid//slope,grid)
    assert top>LEVEL and cap(rows,top)>=top
    assert cap(rows,top+Q(1,grid))<top+Q(1,grid)
    print("maximum on trillionth grid",top*grid,flush=True)
    return top

if __name__=='__main__':
    verify()
