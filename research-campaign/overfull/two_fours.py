"""OpenAI Codex. Profile (2,4,4), with separate swap accounting at j=0."""
from two_threes import cut,dispatch
from cycle_census import major,classes,size,census
from math import factorial
from itertools import product

from overfull_checks import overfull_witness
from collections import Counter

exceptions=Counter()
def certify(e,mult):
    seen={0}
    for _ in range(13):
        for u,v in e:
            if u in seen or v in seen:
                seen.update((u,v))
    mask=overfull_witness(13,e,5)
    assert mask is not None and mask.bit_count()%2==1
    members={i for i in range(13) if mask>>i&1}
    internal=sum(u in members and v in members for u,v in e)
    assert internal>5*(len(members)//2)
    key='connected' if len(seen)==13 else 'disconnected'
    exceptions[key]+=mult
    exceptions[key+'_orbits']+=1

def first():
    # All major degrees are four. The two blocks of four may be exchanged.
    ordinary=swap=0
    count=lambda parts: major(tuple(sorted((a,4,0) for a in parts)))
    for a,b in product(classes(2),classes(4)):
        swap+=size(a)*size(b)*factorial(4)*count(a+tuple(2*t for t in b))
        for c in classes(4):
            ordinary+=size(a)*size(b)*size(c)*count(a+b+c)
    order=factorial(2)*factorial(4)**2
    assert ordinary%order==0 and (ordinary+swap)%(2*order)==0
    return ordinary//order,(ordinary+swap)//(2*order)

def stratum(j,propose):
    singles=(2,)*(4-j)+(4,)*(4-j)
    if j==0:
        left,right=(2,)*4,(4,)*4+(1,1)
    elif j==1:
        left,right=singles,(1,1,6,0)
    elif j==2:
        left,right=singles+(1,1),(6,6,0,0)
    elif j==3:
        left,right=singles+(6,)*3,(1,1)+(0,)*3
    else:
        left,right=(6,)*4,(1,1)+(0,)*4
    assert sorted(left+right)==sorted(singles+(1,1)+(6,)*j+(0,)*j)
    return cut(j,propose,left,right,(2,4,4),certify)

if __name__=='__main__':
    raw,reduced=first()
    print('first stratum',raw,reduced,flush=True)
    rows=dispatch(stratum,5)
    assert rows[0][0]==raw
    reps,graphs,labels=map(sum,zip(*rows))
    reps+=reduced-raw
    assert (labels,reps)==census((2,4,4),()) and reps==1003624
    print('PASS',reps,graphs,labels,dict(exceptions))
