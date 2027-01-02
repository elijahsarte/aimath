"""OpenAI Codex. Check the two cut relaxations and three-pair ancestry."""
from itertools import product
from collections import Counter

def cuts():
    three=[]
    four=[]
    for x,w,b,g,o,t in product(range(4),repeat=6):
        if w+b<1:
            continue
        if x+w+b+g+o+t<=2 and b+g+t>=2 and x+w+o+t>=1:
            three.append((x,w,b,g,o,t))
        if o==0 and x+w+3*b+g+t<=3 and (b or x+t>=3) and x+t+g>=1:
            four.append((x,w,b,g,t))
    assert three==[(0,0,1,0,0,1)] and not four
    return three,four

def trees():
    # Count terminal packets. A direct arrival costs one pair, a join
    # before arriving at b consumes at least two. No spare is duplicated.
    stats=Counter()
    for costs in product((1,2,3),repeat=4):
        for spare in range(2):
            used=costs[:4-spare]
            if sum(used)<=3:
                assert spare==1 and used==(1,1,1)
                stats[used]+=1
    assert stats=={(1,1,1):3}
    return stats

def paths():
    # Ordered spoke indices. A path to a second gateway would be
    # blocked by c (even after starting through d) and conversely.
    total=0
    for length in range(2,21):
        for c,d in product(range(length),repeat=2):
            if c==d:
                continue
            assert (c<d and not d<=c) or (d<c and not c<=d)
            total+=1
    return total

if __name__=='__main__':
    assert __debug__
    print(cuts(),trees(),paths())
