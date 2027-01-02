"""OpenAI Codex. Cover the remaining interior rectangles with the improved angular caps."""
from inverse_slope_cover import Q,R,LEVEL,corners,records,point_lower52,cap,interval_lower
from inverse_bisect import FILE,json,reprice,included
from inverse_next import shifted
from inverse_projection import bounds
from inverse_slope_disks import verify,THIRTEEN
from inverse_second import bound

EXPECTED=[tuple(map(Q,line.split())) for line in """
3/40 7/80 17/20 9/10
7/80 1/10 4/5 9/10
3/20 7/40 9/10 19/20
1/5 9/40 9/10 19/20
9/40 1/4 9/10 19/20
1/4 11/40 9/10 19/20
11/40 23/80 9/10 19/20
23/80 3/10 9/10 19/20
27/80 7/20 9/10 19/20
7/20 29/80 9/10 19/20
29/80 3/8 9/10 19/20
3/8 31/80 9/10 19/20
31/80 2/5 9/10 19/20
2/5 13/32 37/40 19/20
13/32 33/80 37/40 19/20
33/80 67/160 37/40 19/20
67/160 17/40 37/40 19/20
""".strip().splitlines()]


def generate():
    from inverse_arc import generate as exchange
    return exchange([(Q(j,40),Q('.9')) for j in (12,13)],rounds=4,target=Q('.451'))


def levels(target):
    plain,_=records()
    def extra(name):
        return reprice(json.loads(FILE.with_name('inverse_'+name+'.json').read_text()),target)
    p=extra('subarc')|extra('rim_refine')|extra('lowline')|extra('slope_finish')
    t=sorted(x for x,v in p if v==Q('.95'))
    cells=[(a,b,Q('.9'),Q('.95')) for a,b in zip(t,t[1:])]
    cells.extend([(t[0],t[1],Q('.8'),Q('.9'))])
    for c in cells:
        for x in corners(c):
            if x not in p:
                row=plain[x]
                assert (Q(row['t']),Q(row['v']))==x
                p[x]=point_lower52(row,R)
    return cells,p


def cover(target):
    assert __debug__ and bounds() and verify(THIRTEEN)<Q('.40819') and bound()<Q('1.769')
    cells,p=levels(target)
    result=[]
    for c in cells:
        a,b,d,e=c
        x,y,z,w=[p[k] for k in corners(c)]
        lo=interval_lower(x,z,cap((a,b,d,d),0),b-a)
        hi=interval_lower(y,w,cap((a,b,e,e),0),b-a)
        span=interval_lower(lo,hi,cap(c,1),e-d)
        print(a,b,d,*map(float,(lo,hi,span)),flush=True)
        if span>=target:
            result.append(c)
    return result

def finish(weak):
    assert __debug__ and weak==EXPECTED and len(weak)==17
    rect=cover(LEVEL)
    assert all(included(c,rect) for c in weak)
    print('joint angular',LEVEL,flush=True)


if __name__=='__main__':
    from inverse_slope_cover import explore
    shifted()
    finish(explore())
