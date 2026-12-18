"""OpenAI Codex. Complete both finite comparisons at the conditional .4515 level."""
from inverse_edge_core import (Q,Path,json,corners,GROUPS,CASES,NEW,DATA,OUT,RUN,FILE,
                               EXTRA,generate,reprice,score,included,T,check as groups)
from inverse_edge_strip import FILE as EDGE,check as strips
from inverse_edge_slope import check as tangents
from inverse_recenter_core import bridge,replay
from inverse_renew import verify as shifted

PATCH=Path(__file__).with_suffix('.json')
POINTS=[(Q(j,80),Q(0)) for j in range(28,33)]+[(Q(1,2),Q(9,20))]


def propose():
    return generate(POINTS,rounds=5,target=T)


def check():
    assert __debug__ and T==Q('.4515')
    p={}
    weak=replay(T,prices=p)
    assert len(p)==991 and len(weak)==87
    assert {c for c,v in weak.items() if v<Q('.451')}==set(CASES)
    rest=[c for c in weak if not included(c,GROUPS)]
    assert len(rest)==53
    keys={k for c in rest for k in corners(c)}
    for f in [NEW,DATA,OUT,RUN,FILE.with_name('inverse_lowline.json'),EXTRA]:
        rows=[r for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys]
        for k,v in reprice(rows,T).items():
            p[k]=max(v,p[k])
    for count in (48,10,8):
        rest=[c for c in rest if score(c,p)<T]
        print('weak',len(rest),flush=True)
        assert len(rest)==count
        for k in sorted({k for c in rest for k in corners(c)}):
            p[k]=max(bridge(k,p,axis) for axis in (0,1))
    assert len(rest)==8
    rows=json.loads(PATCH.read_text())
    assert [tuple(map(Q,r[0])) for r in rows]==POINTS
    for f in [EDGE,PATCH]:
        for k,v in reprice(json.loads(f.read_text()),T).items():
            p[k]=max(v,p.get(k,Q(-1)))
    floors=[score(c,p) for c in rest]
    print('last eight',list(map(float,floors)),flush=True)
    assert min(floors)>=T
    groups()
    shifted()
    strips()
    tangents()
    print('joint conditional',T,flush=True)


if __name__=='__main__':
    check()
