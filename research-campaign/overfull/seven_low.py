"""OpenAI Codex. Six major columns refined by successive incidence rows."""
from two_threes import dispatch,core,ctypes,Counter,prod,factorial
from cycle_census import census,low_catalog,perms
from overfull_checks import overfull_witness
from functools import lru_cache
from itertools import combinations

DS=(4,)*7
CAT=list(low_catalog(DS,13))

def masks(dem):
    def visit(i,cols):
        if i<0:
            yield cols
            return
        # Within equal columns all new 1 bits form a suffix.
        for subset in combinations(range(6),dem[i]):
            if any(cols[j].bit_count()>=3 or
                   (j<5 and cols[j]==cols[j+1] and j+1 not in subset) for j in subset):
                continue
            new=list(cols)
            for j in subset:
                new[j]|=1<<i
            if sum(min(i,3-x.bit_count()) for x in new)>=sum(dem[:i]):
                yield from visit(i-1,tuple(sorted(new)))
    if sum(dem)<=18:
        yield from visit(6,(0,)*6)

@lru_cache(None)
def completions(deg):
    graphs=frozenset(tuple(sorted(e)) for e in core.degree_graphs(deg))
    assert len(graphs)==core.degree_count(tuple(sorted(deg)))
    return graphs

def lifts(a,b):
    if a==b and len(set(a))==6:
        yield tuple(range(6))
        return
    order=tuple(b.index(x) for x in a) if len(set(b))==6 else None
    if order is not None:
        yield order
        return
    def go(part):
        if len(part)==6:
            yield part
            return
        for j,y in enumerate(b):
            if j not in part and a[len(part)]==y:
                yield from go(part+(j,))
    yield from go(())

def stratum(index,propose):
    low=CAT[index][0]
    expected=census(DS,low)
    if len(low)<5:
        assert expected==(0,0)
        return (0,)*4
    maps=[tuple(core.image(m,p) for m in range(128)) for p in perms(DS)
          if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low)]
    dem=tuple(4-d for d in core.degrees(7,low))
    todo=set(masks(dem))
    reps=graphs=over=labels=0
    for seed in sorted(todo):
        if seed not in todo:
            continue
        assert all(m.bit_count()<=3 for m in seed)
        assert tuple(sum(m>>i&1 for m in seed) for i in range(7))==dem
        images=[tuple(f[m] for m in seed) for f in maps]
        orb={tuple(sorted(a)) for a in images}
        assert orb<=todo
        todo-=orb
        group={p for a in images if tuple(sorted(a))==seed for p in lifts(a,seed)}
        assert group
        deg=tuple(5-m.bit_count() for m in seed)
        rest=set(completions(deg))
        mult=factorial(6)//prod(factorial(c) for c in Counter(seed).values())
        labels+=len(orb)*mult*len(rest)
        cross=low+tuple((i,7+j) for j,m in enumerate(seed) for i in range(7) if m>>i&1)
        for edges in sorted(rest):
            if edges not in rest:
                continue
            if len(group)>1:
                orbit={tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in edges)) for p in group}
            else:
                orbit={edges}
            assert orbit<=rest
            rest-=orbit
            e=tuple(sorted(cross+tuple((7+u,7+v) for u,v in edges)))
            d=core.degrees(13,e)
            assert d==list(DS)+[5]*6 and core.val(13,e,d,5)
            out=(ctypes.c_uint8*len(e))()
            if propose(len(e),bytes(y for edge in e for y in edge),out):
                col=tuple(out)
            else:
                col=core.matching_color(13,e,5)
                if col is None:
                    col=core.checked_coloring(13,e,5)
            weight=len(orb)*len(orbit)
            if col is None:
                m=overfull_witness(13,e,5)
                assert m and m.bit_count()%2
                assert sum((m>>u&1)*(m>>v&1) for u,v in e)>5*(m.bit_count()//2)
                over+=weight
            else:
                assert core.verify_coloring(13,e,5,col)
            graphs+=weight
            reps+=1
        assert not rest
    assert not todo and (labels,reps)==expected
    print(index,labels,reps,graphs,over,flush=True)
    return labels,reps,graphs,over

if __name__=='__main__':
    rows=dispatch(stratum,len(CAT))
    totals=list(map(sum,zip(*rows)))
    assert len(rows)==29 and totals[:2]==[6971470200,1204415]
    print('PASS',totals)
