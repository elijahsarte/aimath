"""OpenAI Codex. Exact quotient by a matching stabilizer and a four-set."""
from itertools import permutations,combinations
from math import factorial
from cycle_census import census,core

def internal(n,degree):
    pairs=list(combinations(range(n),2))
    group=[p for p in permutations(range(n)) if n==4 or
           all(p[i]//2==p[i+1]//2 for i in range(0,6,2))]
    assert len(group)==(24 if n==4 else 48)
    moves={p:[1<<pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs] for p in group}
    todo=set(range(1<<len(pairs)))
    for mask in range(1<<len(pairs)):
        if mask not in todo:
            continue
        ids=[i for i in range(len(pairs)) if mask>>i&1]
        images={p:sum(bits[i] for i in ids) for p,bits in moves.items()}
        orbit=set(images.values())
        assert orbit<=todo
        todo-=orbit
        stab=[p for p,x in images.items() if x==mask]
        assert len(stab)*len(orbit)==len(group)
        edges=[pairs[i] for i in ids]
        needs=tuple(degree-d for d in core.degrees(n,edges))
        if min(needs)>=0:
            yield edges,needs,len(orbit),stab
    assert not todo

def fill(rows,cols):
    if not rows:
        assert not any(cols)
        yield ()
        return
    for js in combinations(range(4),rows[0]):
        new=tuple(d-(j in js) for j,d in enumerate(cols))
        if min(new)>=0 and max(new)<len(rows):
            for rest in fill(rows[1:],new):
                yield (sum(1<<j for j in js),)+rest

def run():
    assert __debug__
    ds=(2,2,2)
    labels,expected=census(ds,())
    right=list(internal(4,5))
    reps=graphs=0
    for a,rows,ma,ga in internal(6,4):
        for b,cols,mb,gb in right:
            if sum(rows)!=sum(cols):
                continue
            todo=set(fill(rows,cols))
            maps=[tuple(sum(1<<q[j] for j in range(4) if m>>j&1) for m in range(16)) for q in gb]
            base=[(i//2,3+i) for i in range(6)]+[(u+3,v+3) for u,v in a]+[(u+9,v+9) for u,v in b]
            for x in sorted(todo):
                if x not in todo:
                    continue
                orb={tuple(f[x[i]] for i in p) for p in ga for f in maps}
                assert orb<=todo
                todo-=orb
                e=tuple(sorted(base+[(i+3,j+9) for i,m in enumerate(x) for j in range(4) if m>>j&1]))
                d=core.degrees(13,e)
                assert d==list(ds)+[5]*10 and core.val(13,e,d,5)
                col=core.matching_color(13,e,5)
                if col is None:
                    col=core.checked_coloring(13,e,5)
                assert col is not None and core.verify_coloring(13,e,5,col)
                graphs+=ma*mb*len(orb)
                reps+=1
            assert not todo
    mult=factorial(10)//(2**3*factorial(4))
    assert graphs*mult==labels and reps==expected==48442
    print('PASS',reps,graphs,labels)

if __name__=='__main__':
    run()
