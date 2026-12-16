"""OpenAI Codex. Full local credits for the possible incident masks of each tile."""
from collections import defaultdict
from functools import lru_cache
from edge_table import Q,index,digest,SCALE,PATH
from forest_opt import subsets
from ray_blocks import data,labels,hessian,N,shifted,exact,n,square
from gap_disks import axes,geometry
from interior_rays import disks,check

FILE=PATH.with_name('mask_prices.txt')


def instances():
    records={}
    lab=labels(records)
    assert set(lab)==set(records) and len(records)==672
    adj=defaultdict(set)
    for u,v in index():
        adj[u].add(v)
        adj[v].add(u)
    return records,adj


def domains(records,adj):
    return sorted((v,tuple(sorted(s))) for v in records
                  for s in subsets(sorted(adj[v])))


def price_tile(tile,records):
    j,_,(_,s,o)=records[0]
    orient=1-2*o
    normals={tuple(orient*x for x in axes[(s+j+orient*k)%3]):k for k in range(3)}
    z,odd,values=data(records,16)
    coeffs=hessian(z,N-1)
    def price(h,r):
        total=0
        for k,t in enumerate(h):
            factor,power,det,den=values[k]
            g=factor*(t.cc() if odd else t)
            num=(2*square(g) if not k else max(Q(0),(det*g*g.cc()+power*g*g).lo()))
            total+=int(SCALE*r**(2*k+4)*num/(16*(k+1)**2*(k+2)*den.hi()))
        return total
    @lru_cache(None)
    def ray(k,d,r):
        return price(shifted(z,-n[k]*exact(d),d,count=8,coeffs=coeffs),r)
    def score(others):
        touched={normals[(u[0]-tile[0],u[1]-tile[1])] for u in others}
        assert len(touched)==len(others)
        if touched:
            center,d,r=geometry(touched)
            base=price(shifted(z,center,d,coeffs=coeffs),r)
        else:
            base=price(coeffs[:16],Q(1,2))
        return base+sum(ray(k,d,r) for k,(d,r) in enumerate(disks(touched)))
    return score


def read():
    records,adj=instances()
    keys=domains(records,adj)
    lines=FILE.read_text(encoding='ascii').splitlines()
    assert lines[0]==digest(keys) and len(lines)==len(keys)+1
    local=defaultdict(dict)
    for (v,s),line in zip(keys,lines[1:]):
        assert int(line)>=0
        local[v][frozenset(s)]=int(line)
    return dict(local)


if __name__=='__main__':
    assert __debug__
    check()
    records,adj=instances()
    keys=domains(records,adj)
    lines=[digest(keys)]
    last=None
    for v,s in keys:
        if v!=last:
            price=price_tile(v,records[v])
            last=v
        lines.append(str(price(s)))
    result='\n'.join(lines)+'\n'
    if FILE.exists():
        assert FILE.read_text(encoding='ascii')==result
    else:
        with FILE.open('x',encoding='ascii') as out:out.write(result)
    assert sum(map(len,read().values()))==len(keys)
    print(len(keys),len(result))
