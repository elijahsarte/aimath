"""OpenAI Codex. Repair interior deficits after optimized interpolation."""
from inverse_recenter_core import Q,corners,records,R,point_lower52,score,replay
from inverse_arc import generate,reprice,Path,json

LOW=Q('.4505')
HIGH=Q('.451')
DATA=Path(__file__).with_suffix('.json')
CASES=[tuple(map(Q,s.split())) for s in """
19/40 39/80 41/80 21/40
17/40 9/20 7/8 9/10
5/16 13/40 19/40 1/2
5/16 13/40 1/2 21/40
13/40 27/80 19/40 1/2
13/40 27/80 1/2 21/40
1/10 9/80 4/5 9/10
9/20 19/40 13/20 7/10
5/16 13/40 7/10 29/40
5/16 13/40 29/40 3/4
13/40 27/80 7/10 29/40
13/40 27/80 29/40 3/4
17/40 9/20 17/20 7/8
19/40 39/80 39/80 1/2
33/80 17/40 7/8 9/10
5/16 13/40 9/20 19/40
13/40 27/80 9/20 19/40
19/40 77/160 1/2 41/80
27/80 7/20 19/40 1/2
27/80 7/20 1/2 21/40
11/32 7/20 9/20 19/40
27/80 11/32 9/20 19/40
3/10 5/16 29/40 3/4
3/10 5/16 3/4 31/40
5/16 13/40 3/4 31/40
9/80 1/8 4/5 9/10
17/40 9/20 33/40 17/20
2/5 33/80 7/8 9/10
7/20 29/80 19/40 1/2
7/20 29/80 9/20 19/40
""".strip().splitlines()]


def floors(cases,rows,target):
    plain,_=records()
    keys=sorted({k for c in cases for k in corners(c)})
    prices={k:point_lower52(plain[k],R) if k in plain else Q(-1) for k in keys}
    if rows:
        for k,v in reprice(rows,target).items():
            prices[k]=max(prices[k],v)
    for c in cases:
        val=score(c,prices)
        print(*map(str,c),float(val),[round(float(prices[k]),6) for k in corners(c)],flush=True)
        yield val


def initial():
    keys=sorted({k for c in CASES[:2] for k in corners(c)})
    return generate(keys,rounds=3,target=Q('.4515'))


def shifted(t):
    from inverse_renew import prepared,test
    p,l=prepared()
    assert test(p,l,t,t,Q('.018'))
    print('shifted',t,flush=True)


def finish():
    rows=json.loads(DATA.read_text())
    assert {tuple(map(Q,r[0])) for r in rows}=={k for c in CASES[:2] for k in corners(c)}
    assert min(floors(CASES[:2],rows,LOW))>=LOW


def all_cases():
    from inverse_angular_run import check
    assert __debug__
    shifted(LOW)
    check(LOW)
    weak=replay(Q('.4515'))
    assert len(weak)==87
    assert {c for c,v in weak.items() if v<LOW}==set(CASES[:2])
    assert {c for c,v in weak.items() if v<HIGH}==set(CASES)
    finish()
    print('angular',LOW,flush=True)


if __name__=='__main__':
    all_cases()
