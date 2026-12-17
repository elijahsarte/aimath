"""OpenAI Codex. Profile 334 by cuts respecting the equal-degree swap."""
from four_low import dispatch,fill,core,permutations,combinations,ctypes,Counter,prod,factorial
from cycle_census import census
from quintic_r82_checks import incidence,image,ordered_count
from overfull_checks import overfull_witness
from functools import lru_cache

DS=(3,3,4)
SWAP=(1,0,2)

def halves(seed,swap):
    keys=sorted(set(seed))
    moved={x for x in seed if swap and image(x,SWAP)!=x}
    for k in (5,6,4):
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
        if min(needs)>=0 and max(needs)<=10-len(seed):
            yield edges,needs,len(orbit),stab
    assert not todo

def block(low,seed,swap,propose):
    left,right=halves(seed,swap)
    k=len(left)
    cross=list(low)+[(i,3+v) for v,x in enumerate(left+right) for i in range(3) if x>>i&1]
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
            base=cross+[(u+3,v+3) for u,v in a]+[(u+3+k,v+3+k) for u,v in b]
            for x in sorted(todo):
                if x not in todo:
                    continue
                orb={tuple(f[x[i]] for i in p) for p in ga for f in maps}
                assert orb<=todo
                todo-=orb
                e=tuple(sorted(base+[(i+3,t+3+k) for i,m in enumerate(x) for t in range(len(cols)) if m>>t&1]))
                d=core.degrees(13,e)
                assert d==list(DS)+[5]*10 and core.val(13,e,d,5)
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

def seeds():
    todo=set(incidence(DS,10,DS))
    result=[]
    for seed in sorted(todo):
        if seed not in todo:
            continue
        alt=tuple(sorted(image(x,SWAP) for x in seed))
        orb={seed,alt}
        assert orb<=todo
        todo-=orb
        left,right=halves(seed,len(orb)==1)
        assert tuple(sorted(left+right))==seed and not set(left)&set(right)
        mult=factorial(10)//prod(factorial(c) for c in Counter(seed).values())
        result.append((seed,len(orb),mult))
    assert not todo and sum(m*k for _,m,k in result)==ordered_count(DS,10,DS)
    return result

def piece(i,propose):
    seed,m,k=seeds()[i]
    r,g,o=block((),seed,m==1,propose)
    print(i,seed,r,m*g,m*k*g,m*o,flush=True)
    return r,m*g,m*k*g,m*o

if __name__=='__main__':
    rows=dispatch(piece,len(seeds()))
    r,g,label,o=map(sum,zip(*rows))
    assert (label,r)==census(DS,())==(48670335214200,7026909)
    print('PASS',r,g,label,o)
