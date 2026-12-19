"""OpenAI Codex. Cross-check completed order-14 six-low strata against Burnside."""
from fourteen_census import count,low_catalog
from pathlib import Path
import sys

DS=(4,)*6
# idx: blocks, labels, orbits, configurations, weighted overfull, fallbacks
ROWS={
    0: (19, 213475649100, 8657, 10187835, 90, 1),
    16: (424, 1723129380000, 687544, 72271470, 0, 0),
    1: (910, 3732752520000, 2033453, 138581050, 12, 1),
    18: (1577, 1723129380000, 3650408, 72271470, 0, 0),
    3: (2116, 7234409013300, 5418849, 273933036, 30, 3),
}

def check(log=None):
    catalog=list(low_catalog(DS,14))
    assert len(catalog)==19
    for i,(blocks,labels,reps,graphs,bad,miss) in ROWS.items():
        assert 0<=i<len(catalog)
        assert (labels,reps)==count(DS,catalog[i][0],14)
        assert 0<blocks<=reps<=graphs<=labels and 0<=bad<=graphs and 0<=miss<=reps
    if log:
        got={}
        for line in Path(log).read_text().splitlines():
            if line.startswith('PASS '):
                assert line.startswith('PASS '+str(DS)+' ')
                i,*fields=map(int,line.split(') ')[1].split())
                assert i not in got
                got[i]=tuple(fields)
        assert all(got[i]==row for i,row in ROWS.items())
    print('historical totals',len(ROWS),tuple(map(sum,zip(*ROWS.values()))))
    print('remaining',sorted(set(range(len(catalog)))-ROWS.keys()))

if __name__=='__main__':
    assert __debug__ and len(sys.argv)<=2
    check(*sys.argv[1:])
