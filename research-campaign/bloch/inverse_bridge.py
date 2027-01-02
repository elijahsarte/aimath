"""OpenAI Codex. Extra stationary samples and a new sparse chain."""
from inverse_stationary_gate import Q, FILE, replay, read, rows_from_reflection, s, test, comparisons
from inverse_stationary_cover import cover
from pathlib import Path
import json

CHAIN=(0,18,40,62,84,106,120,127,134,148,166,188,210,232,254,261,269,275,
       293,315,337,359,381,403,425,447,469,487,493,501)
LEVEL=Q('.44864')
OFFSET=Q('.04')


def verify():
    assert __debug__
    assert s.GRID==64 and s.R==s.S==Q('.59')
    assert s.A0==(0,Q('.1375')) and s.C0==(0,Q('.151'))
    assert s.THRESHOLD==Q('.4485705')
    records=json.loads(FILE.read_text())
    added=json.loads(Path(__file__).with_suffix('.json').read_text())
    assert set(added)=={'50','59','251','242'} and set(records)=={'54','246'}
    records.update(added)
    data=read('shifted_circle52.json')
    assert data['grid']==64 and [r['i'] for r in data['records']]==list(range(256))
    grid=rows_from_reflection(range(256))
    assert len(grid)==508 and CHAIN==tuple(sorted(set(CHAIN))) and CHAIN[0]==0
    prices={}
    selected=[]
    for j in CHAIN:
        point,indices=grid[j]
        for i in indices:
            if i in prices:
                continue
            if str(i) in records:
                prices[i]=replay(i,data,records[str(i)])
            else:
                r=data['records'][i]
                prices[i]=s.lower(r,data['extra']),Q(r['lambda'])
        selected.append((point,[prices[i] for i in indices]))
    assert all(m>=0 for v,m in prices.values())
    bounds=comparisons(selected)
    assert test(selected,bounds,LEVEL,LEVEL,OFFSET)
    print('shifted passed',len(selected),len(prices),LEVEL,OFFSET,sorted(set(map(int,records))&prices.keys()),flush=True)


if __name__=='__main__':
    verify()
    cover(LEVEL)
