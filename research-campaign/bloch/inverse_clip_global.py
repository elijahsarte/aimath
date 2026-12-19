"""OpenAI Codex. Full conditional replay from the node records, including the shifted branch."""
from hashlib import sha256
from inverse_clip import test,prepare
from inverse_clip_cells import Q,update,interior
from inverse_clip_east import sweep
from inverse_clip_join import lift
from inverse_clip_stubborn import check
from inverse_clip_sharp import TARGET,exterior

LEVEL=Q('.4524')

def fingerprint(p):
    assert len(p)==991
    d=sha256()
    for (x,y),value in sorted(p.items()):
        for q in (x,y,value):
            d.update((hex(q.numerator)+'/'+hex(q.denominator)+'\n').encode('ascii'))
    return d.hexdigest()

def base():
    p=interior()
    assert fingerprint(p)=='d771ac45e7ae59a4e72c3a699f523cdf95ff78e75082d79bfb1c78c254c92bd9'
    return p

def inside(p):
    p=check(lift(update(p)))
    counts,left=sweep(p,LEVEL)
    assert counts==[18,0] and not left
    print('interior passes',LEVEL,flush=True)
    return p

def outside():
    assert __debug__ and LEVEL<TARGET==Q('.45275855')
    assert test(*prepare(),TARGET,Q('.02004666'))>Q('.0013351')
    p=exterior()
    assert len(p)==32 and min(p.values())>Q('.45257412')
    print('shifted and exterior pass',LEVEL,flush=True)
    return p

if __name__=='__main__':
    assert __debug__
    outside()
    inside(base())
    print('joint conditional',LEVEL)
