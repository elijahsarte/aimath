"""OpenAI Codex. Verify the unique feasible 3334444 stratum at order fourteen."""
from fourteen_census import count,profile
from cycle_census import core
from itertools import combinations
from math import factorial,prod
from collections import Counter
from triple_three import lifts
from quintic_r82_checks import image
from overfull_checks import overfull_witness

D=(3,)*3+(4,)*4
LOW=((0,3),(4,5),(4,6),(5,6))

def seeds():
    low=[sum(1<<i for i in c) for c in combinations(range(3),2)]
    high=[sum(1<<i for i in c) for c in combinations(range(3,7),3)]
    # Degree-three masks omit row i exactly 4-demand_i times.
    # The complementary masks in the last three columns behave analogously.
    return tuple(sorted([low[2],low[2],low[0],low[1],high[0],high[1],high[2]]))

def run():
    assert __debug__
    for d in [(3,)*5+(4,)*2,(3,)*2+(4,)*6]:
        assert profile(d,14)[1:]==(0,0,0)
    assert profile(D,14)==(14,1,1393560,37)
    assert count(D,LOW,14)==(1393560,37)
    seed=seeds()
    base=LOW+tuple((i,7+j) for j,m in enumerate(seed) for i in range(7) if m>>i&1)
    assert core.degrees(14,base)[:7]==list(D)
    deg=tuple(5-m.bit_count() for m in seed)
    group=set()
    for p in core.perms(D):
        if {tuple(sorted((p[i],p[j]))) for i,j in LOW}==set(LOW):
            mapped=tuple(image(m,p) for m in seed)
            assert tuple(sorted(mapped))==seed
            group.update(lifts(mapped,seed))
    assert len(group)==24
    todo={tuple(sorted(e)) for e in core.degree_graphs(deg)}
    graphs=len(todo)
    assert graphs==core.degree_count(tuple(sorted(deg)))
    assert graphs*factorial(7)//prod(factorial(m) for m in Counter(seed).values())==1393560
    reps=bad=0
    while todo:
        e=min(todo)
        orbit={tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in e)) for p in group}
        assert orbit<=todo
        todo-=orbit
        full=tuple(sorted(base+tuple((7+i,7+j) for i,j in e)))
        d=core.degrees(14,full)
        assert d==list(D)+[5]*7 and core.val(14,full,d,5)
        col=core.matching_color(14,full,5)
        if col is None:
            col=core.checked_coloring(14,full,5)
        if col is None:
            mask=overfull_witness(14,full,5)
            assert mask and sum((mask>>i&1)*(mask>>j&1) for i,j in full)>5*(mask.bit_count()//2)
            bad+=len(orbit)
        else:
            assert core.verify_coloring(14,full,5,col)
        reps+=1
    assert reps==37 and bad==0
    print('PASS',seed,graphs,reps,bad)

if __name__=='__main__':
    run()
