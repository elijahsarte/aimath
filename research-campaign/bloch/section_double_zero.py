"""OpenAI Codex. Double-zero Schwarz-Pick cap on every shifted sample arc."""
from math import isqrt
from mirrored_shift import geometry, rows_from_reflection, samples, comparisons, s, test, Q, THRESHOLD
from unequal_affine_center import WITNESS


def bounds(rows):
    out=[]
    for i,(original,w,y) in enumerate(comparisons(rows)):
        q2=max(sum(x*x for x in geometry(*rows[j%len(rows)][0])[1]) for j in (i,i+1))
        upper=Q(isqrt(q2.numerator*10**16//q2.denominator)+1,10**8)
        assert q2<=upper**2
        def cap(b):
            assert upper<b<1
            k=2*upper/(1-upper**4/b**4)/(b*b*(1-b*b))
            return s.S*s.S*k+1/(4*k*(1-b*b)**2)
        out.append((min(original,min(cap(Q(j,200)) for j in range(146,190))),w,y))
    return out


RAISED=Q('.448602292402')
CENTER=Q(13406419303,250000000000)


def verify():
    assert __debug__
    rows=rows_from_reflection(samples())
    assert len(rows)==508
    limits=bounds(rows)
    target=WITNESS[0]
    assert RAISED-target==Q(1,10**9) and THRESHOLD<target
    assert all(c>target and 0<w<1 for c,w,_ in limits)
    assert all(m>=0 for _,row in rows for _,m in row)
    assert test(rows,limits,target,RAISED,CENTER)
    print(len(rows),'shifted arcs, target, threshold, offset',target,RAISED,CENTER,flush=True)


if __name__=='__main__':
    verify()
