"""OpenAI Codex. Exact internal cuts for four low vertices with one possible swap."""
from two_threes import dispatch,fill,core,permutations,combinations,ctypes,Counter,prod,factorial
from cycle_census import census,low_catalog
from quintic_r82_checks import incidence,image,ordered_count
from overfull_checks import overfull_witness

DS=(2,3,4,4)
SWAP=(0,1,3,2)

def halves(seed,swap):
    # Never split a mask type or put moved types on both sides.
    keys=sorted(set(seed))
    moved={x for x in seed if swap and image(x,SWAP)!=x}
    for k in (5,4,6,3):
        for mask in range(1<<len(keys)):
            pick={x for j,x in enumerate(keys) if mask>>j&1}
            if moved<=pick and sum(x in pick for x in seed)==k:
                return tuple(x for x in seed if x in pick),tuple(x for x in seed if x not in pick)
    raise AssertionError(seed)

def internal(seed,swap):
    pairs=list(combinations(range(len(seed)),2))
    target={seed}
    if swap:
        target.add(tuple(image(x,SWAP) for x in seed))
    moves={p:[1<<pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs]
           for p in permutations(range(len(seed))) if tuple(seed[i] for i in p) in target}
    todo=set(range(1<<len(pairs)))
    for m in range(1<<len(pairs)):
        if m not in todo:
            continue
        ids=[i for i in range(len(pairs)) if m>>i&1]
        images={p:sum(bits[i] for i in ids) for p,bits in moves.items()}
        orbit=set(images.values())
        assert orbit<=todo
        todo-=orbit
        stab=[p for p,x in images.items() if x==m]
        assert len(stab)*len(orbit)==len(moves)
        edges=[pairs[i] for i in ids]
        needs=tuple(5-x.bit_count()-d for x,d in zip(seed,core.degrees(len(seed),edges)))
        if min(needs)>=0 and max(needs)<=9-len(seed):
            yield edges,needs,len(orbit),stab
    assert not todo

def block(low,seed,swap,propose):
    left,right=halves(seed,swap)
    k=len(left)
    cross=list(low)+[(i,4+v) for v,x in enumerate(left+right) for i in range(4) if x>>i&1]
    rights=list(internal(right,False))
    reps=graphs=over=0
    for a,rows,ma,ga in internal(left,swap):
        for b,cols,mb,gb in rights:
            if sum(rows)!=sum(cols):
                continue
            todo=set(fill(rows,cols))
            if not todo:
                continue
            maps=[tuple(sum(1<<q[t] for t in range(len(q)) if m>>t&1)
                        for m in range(1<<len(q))) for q in gb]
            base=cross+[(u+4,v+4) for u,v in a]+[(u+4+k,v+4+k) for u,v in b]
            for x in sorted(todo):
                if x not in todo:
                    continue
                orb={tuple(f[x[i]] for i in p) for p in ga for f in maps}
                assert orb<=todo
                todo-=orb
                e=tuple(sorted(base+[(i+4,t+4+k) for i,m in enumerate(x) for t in range(len(cols)) if m>>t&1]))
                d=core.degrees(13,e)
                assert d==list(DS)+[5]*9 and core.val(13,e,d,5)
                out=(ctypes.c_uint8*len(e))()
                if propose(len(e),bytes(y for edge in e for y in edge),out):
                    col=tuple(out)
                else:
                    col=core.matching_color(13,e,5)
                    if col is None:
                        col=core.checked_coloring(13,e,5)
                weight=ma*mb*len(orb)
                if col is None:
                    mask=overfull_witness(13,e,5)
                    assert mask and mask.bit_count()%2
                    assert sum((mask>>u&1)*(mask>>v&1) for u,v in e)>5*(mask.bit_count()//2)
                    over+=weight
                else:
                    assert core.verify_coloring(13,e,5,col)
                graphs+=weight
                reps+=1
            assert not todo
    assert graphs==core.degree_count(tuple(sorted(5-t.bit_count() for t in seed)))
    return reps,graphs,over

def stratum(index,propose):
    low=list(low_catalog(DS,13))[index][0]
    allow={tuple(sorted((SWAP[u],SWAP[v]))) for u,v in low}==set(low)
    demand=tuple(d-h for d,h in zip(DS,core.degrees(4,low)))
    todo=set(incidence(DS,9,demand))
    labels=reps=graphs=over=ordered=0
    for seed in sorted(todo):
        if seed not in todo:
            continue
        alt=tuple(sorted(image(x,SWAP) for x in seed))
        orb={seed,alt} if allow else {seed}
        assert orb<=todo
        todo-=orb
        count,g,bad=block(low,seed,allow and alt==seed,propose)
        mult=factorial(9)//prod(factorial(t) for t in Counter(seed).values())
        ordered+=len(orb)*mult
        labels+=len(orb)*mult*g
        graphs+=len(orb)*g
        over+=len(orb)*bad
        reps+=count
        print(index,seed,count,g,bad,flush=True)
    assert not todo and ordered==ordered_count(DS,9,demand)
    assert (labels,reps)==census(DS,low)
    print('stratum',index,labels,reps,graphs,over,flush=True)
    return labels,reps,graphs,over

if __name__=='__main__':
    rows=dispatch(stratum,len(list(low_catalog(DS,13))))
    totals=list(map(sum,zip(*rows)))
    assert totals[1]==1514349
    print('PASS',totals)
