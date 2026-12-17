"""OpenAI Codex. Replay additional derivative disk constraints."""
from inverse_extended import Q,s,UNIT,lower,read,rows_from_reflection,path,comparisons,test,Path,json,lru_cache


def price_grid(indices,record):
    assert __debug__ and s.GRID==64 and s.R==s.S==Q('.59')
    assert s.A0==(0,Q('.1375')) and s.C0==(0,Q('.151'))
    assert s.THRESHOLD==Q('.4485705')
    data=read('shifted_circle52.json')
    assert data['grid']==64 and [r['i'] for r in data['records']]==list(range(256))
    old=json.loads(Path(__file__).with_name('inverse_support.json').read_text())

    @lru_cache(None)
    def price(i):
        key=str(i)
        if key in record or key in old:
            a,b,rows,extra=record[key] if key in record else [*old[key],[]]
            assert type(a) is type(b) is int
            assert all(type(k) is type(w) is int and w>0 for k,w in rows)
            m=Q(a,UNIT)
            v=lower(i,[(k,Q(w,UNIT)) for k,w in rows],m,Q(b,UNIT),data['extra']+extra,s.THRESHOLD)
        else:
            r=data['records'][i]
            v,m=s.lower(r,data['extra']),Q(r['lambda'])
        assert m>=0
        return Q(v*10**16//1,10**16),m
    grid=rows_from_reflection(range(256))
    assert len(grid)==508 and tuple(indices)==tuple(sorted(set(indices))) and indices[0]==0
    return [(grid[j][0],[price(i) for i in grid[j][1]]) for j in indices]


def explore(record):
    ids=rows_from_reflection(range(256))
    keep=set(map(int,record))|set(map(int,json.loads(Path(__file__).with_name('inverse_support.json').read_text())))
    indices=[j for j,(_,row) in enumerate(ids)
             if set(row)&keep or j%127 in range(0,127,10)]
    rows=price_grid(indices,record)
    for n in (900,1000,1050,1100,1150,1200,1250,1300,1400):
        target=Q(448000+n,10**6)
        best=0
        for i in range(4,26):
            end,chain=path(rows,target,Q(i,500))
            best=max(best,end)
            if end==len(rows):
                print(n,i,[indices[j] for j in chain[:-1]],flush=True)
                break
        else:
            print('fail',n,indices[best],flush=True)


def pack(rows,chain):
    grid=rows_from_reflection(range(256))
    keys={str(i) for j in chain for i in grid[j][1]}
    base=426+len(read('shifted_circle52.json')['extra'])
    out={}
    for k in sorted(keys & set(rows)):
        a,b,weights,extras=rows[k]
        new=[]
        vals=[]
        for i,w in weights:
            if i>=base:
                new.append(extras[i-base])
                i=base+len(new)-1
            vals.append([i,w])
        out[k]=[a,b,vals,new]
    return out


CHAIN=(0,30,60,97,112,120,127,134,142,157,194,224,254,269,275,292,331,381,431,470,482,493)
LEVEL=Q('.4492')
OFFSET=Q('.018')


def verify():
    assert __debug__
    rows=json.loads(Path(__file__).with_suffix('.json').read_text())
    assert pack(rows,CHAIN)==rows
    prices=price_grid(CHAIN,rows)
    assert test(prices,comparisons(prices),LEVEL,LEVEL,OFFSET)
    print('shifted passed',len(prices),len(rows),LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    verify()
