"""OpenAI Codex. Enclose grouped core residuals with new derivative supports."""
from inverse_core_finish import Q,corners,CASES,generate,reprice,Path,json,DATA,records,R,point_lower52,score,HIGH
from inverse_strip_refine import OUT
from inverse_angular_run import DATA as RUN
from inverse_slope_finish import FILE

GROUPS=[tuple(map(Q,line.split())) for line in """
19/40 39/80 39/80 21/40
17/40 9/20 33/40 9/10
2/5 17/40 7/8 9/10
3/10 29/80 9/20 21/40
3/10 27/80 7/10 31/40
1/10 1/8 4/5 9/10
9/20 19/40 13/20 7/10
""".strip().splitlines()]

NEW=Path(__file__).with_suffix('.json')


def initial():
    return generate(sorted({k for i in (0,3,4) for k in corners(GROUPS[i]) if k not in corners(CASES[0])}|
                           {(Q(9,20),Q(33,40)),(Q(19,40),Q(7,10))}),rounds=4,target=Q('.4515'))


def test(target):
    plain,_=records()
    keys={k for c in GROUPS for k in corners(c)}
    p={k:(point_lower52(plain[k],R) if k in plain else Q(-1)) for k in keys}
    for f in [NEW,DATA,OUT,RUN,FILE.with_name('inverse_lowline.json')]:
        rows=[r for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys]
        for k,v in reprice(rows,target).items():
            p[k]=max(v,p[k])
    for c in GROUPS:
        value=score(c,p)
        print(*map(str,c),float(value),[float(p[k]) for k in corners(c)],flush=True)
        yield value


def groups():
    from inverse_bisect import included
    assert __debug__ and all(included(c,GROUPS) for c in CASES)
    values=list(test(HIGH))
    assert len(values)==len(GROUPS)==7 and min(values)>=HIGH


def run():
    from inverse_core_finish import shifted,replay
    from inverse_strip_refine import check
    shifted(HIGH)
    check(HIGH)
    groups()
    weak=replay(Q('.4515'))
    assert len(weak)==87 and {c for c,v in weak.items() if v<HIGH}==set(CASES)
    print('joint',HIGH,flush=True)


if __name__=='__main__':
    run()
