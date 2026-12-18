"""OpenAI Codex. Keep the full low action when supported on a single side."""
from four_low import (core,dispatch,Counter,prod,factorial,combinations,permutations,
    fill,ctypes,census,low_catalog,incidence,image,ordered_count,overfull_witness)
from cycle_census import major
def lifts(a,b):
    assert sorted(a)==list(b)
    def go(part):
        if len(part)==len(b):
            yield part
            return
        for j,y in enumerate(b):
            if j not in part and a[len(part)]==y:
                yield from go(part+(j,))
    yield from go(())

DS=(3,3,3,4)

def halves(seed,group):
    keys=sorted(set(seed))
    moved={x for x in seed if any(image(x,p)!=x for p in group)}
    for k in (5,4,6,3):
        for mask in range(1<<len(keys)):
            pick={x for i,x in enumerate(keys) if mask>>i&1}
            if moved<=pick and sum(x in pick for x in seed)==k:
                return tuple(x for x in seed if x in pick),tuple(x for x in seed if x not in pick)
    return None

def burn(seed,group):
    G={q for p in group for q in lifts(tuple(image(x,p) for x in seed),seed)}
    total=0
    for q in G:
        seen=set()
        cycles=[]
        for i,m in enumerate(seed):
            if i in seen:
                continue
            j=i
            a=0
            while j not in seen:
                assert seed[j].bit_count()==m.bit_count()
                seen.add(j)
                a+=1
                j=q[j]
            cycles.append((a,5-m.bit_count(),0))
        total+=major(tuple(sorted(cycles)))
    assert total%len(G)==0
    return total//len(G)

def internal(seed,swap):
    pairs=list(combinations(range(len(seed)),2))
    target={seed}
    if swap:
        target.update(tuple(image(x,p) for x in seed) for p in swap)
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

def cases(low):
    group=[p for p in core.perms(DS) if {tuple(sorted((p[i],p[j]))) for i,j in low}==set(low)]
    demand=tuple(d-h for d,h in zip(DS,core.degrees(4,low)))
    todo=set(incidence(DS,9,demand))
    ordered=0
    for seed in sorted(todo):
        if seed not in todo:
            continue
        perm={p:tuple(sorted(image(m,p) for m in seed)) for p in group}
        orb=set(perm.values())
        assert orb<=todo
        todo-=orb
        stab=[p for p in group if perm[p]==seed]
        assert len(orb)*len(stab)==len(group)
        use=stab if halves(seed,stab) else [tuple(range(4))]
        assert halves(seed,use)
        k=factorial(9)//prod(factorial(c) for c in Counter(seed).values())
        ordered+=k*len(orb)
        yield seed,stab,use,k,len(orb)
    assert not todo and ordered==ordered_count(DS,9,demand)

def stratum(index,propose):
    low=list(low_catalog(DS,13))[index][0]
    reps=checked=graphs=labels=over=0
    for i,(seed,stab,use,k,m) in enumerate(cases(low)):
        n,g,o=block(low,seed,use,propose)
        assert n==burn(seed,use)
        reps+=n if stab==use else burn(seed,stab)
        graphs+=m*g
        labels+=m*k*g
        checked+=n
        over+=m*o
        print(index,i,seed,n,g,o,flush=True)
    assert (labels,reps)==census(DS,low)
    print('stratum',index,labels,reps,checked,graphs,over,flush=True)
    return labels,reps,checked,graphs,over

if __name__=='__main__':
    totals=list(map(sum,zip(*dispatch(stratum,2))))
    assert totals[1]==6380759
    print('PASS',totals)
