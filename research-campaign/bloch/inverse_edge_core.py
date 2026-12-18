"""OpenAI Codex. Lift the previous thirty residual cells to .4515."""
from inverse_core_boxes import (Q,Path,json,corners,GROUPS,CASES,NEW,DATA,OUT,RUN,FILE,
                                generate,reprice,records,point_lower52,score,R)
from inverse_edge_strip import T
from inverse_arc import included

EXTRA=Path(__file__).with_suffix('.json')
NODE=Q(19,40),Q(13,20)


def initial():
    return generate([NODE],rounds=4,target=T)


def prices(groups,files=()):
    plain,_=records()
    keys={k for c in groups for k in corners(c)}
    p={k:(point_lower52(plain[k],R) if k in plain else Q(-1)) for k in keys}
    for f in [NEW,DATA,OUT,RUN,FILE.with_name('inverse_lowline.json'),*files]:
        rows=[r for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys]
        for k,v in reprice(rows,T).items():
            p[k]=max(v,p[k])
    return p


def check():
    from inverse_slope_cover import slope,THIRTEEN,bounds,bound,P1
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert all(included(c,GROUPS) for c in CASES)
    p=prices(GROUPS)
    assert [i for i,c in enumerate(GROUPS) if score(c,p)<T]==[6]
    rows=json.loads(EXTRA.read_text())
    assert len(rows)==1 and tuple(map(Q,rows[0][0]))==NODE
    p.update(reprice(rows,T))
    values=[score(c,p) for c in GROUPS]
    assert len(values)==7 and min(values)>=T
    print('thirty covered',float(min(values)),flush=True)


if __name__=='__main__':
    check()
