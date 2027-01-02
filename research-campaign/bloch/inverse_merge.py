"""OpenAI Codex. Interlace additional stationary sample certificates."""
from inverse_stationary_gate import FILE,Q,read,rows_from_reflection,path,replay,s,search
from inverse_stationary_gate import comparisons,test
from pathlib import Path
import json
from functools import lru_cache


def prices(extra,indices):
    old=json.loads(FILE.read_text())
    old.update(json.loads(FILE.with_name('inverse_bridge.json').read_text()))
    old.update(extra)
    data=read('shifted_circle52.json')
    assert s.GRID==data['grid']==64 and s.R==s.S==Q('.59')
    assert s.A0==(0,Q('.1375')) and s.C0==(0,Q('.151'))
    assert s.THRESHOLD==Q('.4485705')
    assert [r['i'] for r in data['records']]==list(range(256))

    @lru_cache(None)
    def price(i):
        if str(i) in old:
            v,m=replay(i,data,old[str(i)])
        else:
            r=data['records'][i]
            v,m=s.lower(r,data['extra']),Q(r['lambda'])
        assert m>=0
        return Q(v*10**16//1,10**16),m
    grid=rows_from_reflection(range(256))
    assert len(grid)==508 and tuple(indices)==tuple(sorted(set(indices))) and indices[0]==0
    return [(grid[j][0],[price(i) for i in grid[j][1]]) for j in indices]


def explore(extra):
    ids=rows_from_reflection(range(256))
    # Retain a coarse uniform mesh plus every replacement sample.
    keep=set(map(int,extra))|{50,54,59,242,246,251}
    indices=[j for j,(_,row) in enumerate(ids)
             if set(row)&keep or j%127 in [0,10,20,30,40,50,60,70,80,90,100,110,120]]
    rows=prices(extra,indices)
    for n in (645,650,660,670,680):
        target=Q(448000+n,10**6)
        best=0
        for i in range(10,32):
            end,chain=path(rows,target,Q(i,500))
            best=max(best,end)
            if end==len(rows):
                print(n,i,[indices[j] for j in chain[:-1]],flush=True)
                break
        else:
            print('fail',n,indices[best],flush=True)


if __name__=='__main__':
    file=Path(__file__).with_suffix('.json')
    if not file.exists():
        extra=search([45,57,64,128,249,244,239])
        with file.open('x') as f:
            json.dump(extra,f,separators=(',',':'))
            f.write('\n')
    explore(json.loads(file.read_text()))
