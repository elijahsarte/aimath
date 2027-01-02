"""OpenAI Codex. Propagate the stronger boundary prices back to the last interior cells."""
from inverse_clip_blend import Q,S,best
from inverse_clip_cells import score,corners,bridge
CASES=[tuple(map(Q,row.split())) for row in (
    '63/160 2/5 7/8 9/10','2/5 33/80 7/8 9/10','33/80 17/40 7/8 9/10')]

def strengthen(p,s=S):
    assert min(score(c,p) for c in CASES)>Q('.45229053')
    q=best(p,s)
    for k,v in q.items():
        if k in p:p[k]=max(p[k],v)
    for i in range(3):
        for k in sorted({k for c in CASES for k in corners(c)}):
            p[k]=max(p[k],*(bridge(k,p,axis) for axis in (0,1)))
        print('last',i,[float(score(c,p)) for c in CASES],flush=True)
    return min(score(c,p) for c in CASES)

def check(p):
    from inverse_clip_east import sweep
    from inverse_clip_sharp import TARGET
    level=Q('.45234945')
    counts,left=sweep(p,level)
    assert counts==[22,3,3,3] and left==CASES
    val=strengthen(p,TARGET)
    print('interior minimum on final three, trillionths',val*10**12//1,flush=True)
    assert val>level
    return p

if __name__=='__main__':
    from inverse_clip_cells import update,interior
    from inverse_clip_join import lift
    assert __debug__
    check(lift(update(interior())))
