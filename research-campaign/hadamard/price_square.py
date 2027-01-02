"""OpenAI Codex. Complete all cubic remainders and eliminate nonsquare determinants."""
from price_unique import run,determinant,isqrt
from collections import Counter

def square_screen(c,t,expected=(30,20)):
    leaves=[]
    ok,stats,_=run(c,t,leaves,exhaust=True)
    assert ok and leaves
    dets=Counter()
    for edges in leaves:
        assert len(edges)==len(set(tuple(sorted(z)) for z in edges))==30
        assert all(i!=j and 0<=i<23 and 0<=j<23 for i,j in edges)
        assert sorted(sum(i in e for e in edges) for i in range(23))==[
            d for d,n in enumerate(c+(2,)) for _ in range(n)]
        dets[determinant(edges)]+=1
    squares=[d for d in dets if isqrt(d)**2==d]
    print(t,sum(stats.values()),len(leaves),len(dets),len(squares),flush=True)
    assert (len(leaves),len(dets))==expected
    return squares

if __name__=='__main__':
    assert __debug__
    assert not square_screen((0,4,3,14),9672500)
    assert not square_screen((1,3,2,15),9701300)
