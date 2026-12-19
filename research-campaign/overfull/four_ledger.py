"""OpenAI Codex. Check the order-14 profile 3344 census and optional execution log."""
from fourteen_census import count,low_catalog
from pathlib import Path
import sys

DS=(3,3,4,4)
# Blocks, labeled, orbits, configurations, weighted overfull, fallbacks
ROWS=[
    (95,1763675114355000,124691867,4763975511,475,2244),
    (78,1372531529073600,97198920,4116470688,94,420),
]

def check(log=None):
    catalog=list(low_catalog(DS,14))
    assert len(catalog)==len(ROWS)==2
    expected=[]
    for i,row in enumerate(ROWS):
        blocks,labels,reps,configs,bad,miss=row
        assert count(DS,catalog[i][0],14)==(labels,reps)
        assert 0<blocks<=reps<=configs<=labels and 0<=bad<=configs and 0<=miss<=reps
        expected.append(' '.join(map(str,('PASS',DS,i,*row))))
    totals=list(map(sum,zip(*ROWS)))
    assert totals==[173,3136206643428600,221890787,8880446199,569,2664]
    expected.append(f'COMPLETE {DS} {totals[1:5]}')
    if log:
        assert [s for s in Path(log).read_text().splitlines()
                if not s.startswith('progress ')]==expected
    print('3344 census',totals)

if __name__=='__main__':
    assert __debug__ and len(sys.argv)<=2
    check(*sys.argv[1:])
