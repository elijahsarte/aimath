"""OpenAI Codex. Replay sparse shifted paths with free sample supports."""
from inverse_stationary_gate import s,Q,read,rows_from_reflection,lower,path,UNIT,comparisons,test
from pathlib import Path
from functools import lru_cache
import json


def prices(extra,indices):
    data=read('shifted_circle52.json')
    assert s.GRID==data['grid']==64 and s.R==s.S==Q('.59')
    assert s.A0==(0,Q('.1375')) and s.C0==(0,Q('.151'))
    assert s.THRESHOLD==Q('.4485705')
    assert [r['i'] for r in data['records']]==list(range(256))

    @lru_cache(None)
    def price(i):
        if str(i) in extra:
            a,b,rows=extra[str(i)]
            assert type(a) is type(b) is int
            assert all(type(k) is type(w) is int and w>0 for k,w in rows)
            m=Q(a,UNIT)
            v=lower(i,[(k,Q(w,UNIT)) for k,w in rows],m,Q(b,UNIT),data['extra'],s.THRESHOLD)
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
    keep=set(map(int,extra))
    indices=[j for j,(_,row) in enumerate(ids)
             if set(row)&keep or j%127 in range(0,127,10)]
    rows=prices(extra,indices)
    for n in (670,680,690,695,700,705,710):
        target=Q(448000+n,10**6)
        best=0
        for i in range(12,26):
            end,chain=path(rows,target,Q(i,500))
            best=max(best,end)
            if end==len(rows):
                print(n,i,[indices[j] for j in chain[:-1]],flush=True)
                break
        else:
            print('fail',n,indices[best],flush=True)



LEVEL=Q('.448705')
OFFSET=Q('.036')
CHAIN=(0,20,60,97,112,120,127,134,142,157,187,217,254,261,269,272,275,292,
       324,381,421,461,482,490,493,498)


def verify():
    assert __debug__
    extra=json.loads(Path(__file__).with_name('inverse_support.json').read_text())
    assert sorted(map(int,extra))==[45,50,54,59,64,128,232,235,239,242,244,246,249,251]
    rows=prices(extra,CHAIN)
    assert test(rows,comparisons(rows),LEVEL,LEVEL,OFFSET)
    print('shifted passed',len(rows),LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    verify()
