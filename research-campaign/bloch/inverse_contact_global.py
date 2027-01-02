"""OpenAI Codex. Combine minimizing contacts and ordinary prices at .45265."""
from inverse_clip_global import outside,inside,base,sweep,fingerprint,Q,TARGET
from inverse_contact_chord import B,EAST,passes,distance
from inverse_contact_cap import cap,prices
from inverse_contact_real import X,symmetric,price,LEVEL,S

LAST=tuple(map(Q,('17/40','9/20','7/8','9/10')))
SECOND=(LAST[0],LAST[2])

def finish(p):
    assert fingerprint(p)=='e54aaa765c571b3c0c9069476ba582c03954554b310cbbde26b9948d5fc68e6e'
    for level,n in [('.45245',11),('.45257412',21),('.452646',35),('.45265',1)]:
        counts,left=sweep(p,Q(level))
        assert counts==[n,1,1,1] and left==[LAST]
    assert fingerprint(p)=='0c8d71ee2d2205571a71ff503e71b484410d150ae432f722466baab12c4ea985'
    assert Q(level)==LEVEL
    x,y=SECOND
    assert (3-x*x)*x*x*y<1-3*x*x
    v=Q('.452989885861')
    assert LEVEL<v<=p[SECOND]<B
    gap=(1-((B-v)/(B-LEVEL))**2)/4-distance(LAST,SECOND)
    print('last chord margin in trillionths',gap*10**12//1,flush=True)
    assert gap>Q('.00002199')
    return p

def outer(panels):
    from inverse_projection import bounds,P0
    from inverse_second import bound
    from inverse_contact import C,M
    assert __debug__ and TARGET==S and LEVEL==Q('.45265')<S<B
    assert bounds()[1]<B and 2*P0<C and bound()<M and cap()<B
    p=prices()
    p[X,symmetric(X)[0]]=price()
    assert len(p)==22 and all(v<B for v in p.values())
    assert passes(EAST,p,LEVEL,24)==(67,None)
    a,b,d,e=EAST
    rest=[v for (x,y,u,z),v in panels.items() if not (a<=x<y<=b and d<=u<z<=e)]
    assert len(panels)==32 and len(rest)==17 and min(rest)>LEVEL
    print('shifted and 32 exterior panels pass',LEVEL,flush=True)
    return p

if __name__=='__main__':
    assert __debug__
    outer(outside())
    finish(inside(base()))
    print('joint conditional contact',LEVEL)
