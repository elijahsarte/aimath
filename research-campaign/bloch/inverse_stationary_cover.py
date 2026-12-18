"""OpenAI Codex. Reprice the angular branch after changing the shifted samples."""
from inverse_band import band, WIDTH, LEVEL
from inverse_angular import STRIP_START, replay, tiles, in_strip, Q
from antipodal_strip import point_lower52, records, R, interval_lower
from moving import envelope


def strip(threshold):
    plain,_=records()
    from functools import lru_cache
    @lru_cache(None)
    def price(t,v):
        return point_lower52(plain[t,v],R)
    d=STRIP_START
    xs=sorted(t for t,v in plain if v==d)
    assert len(xs)==74 and xs[0]==Q('.05') and xs[-1]==Q('.4')
    residual=[]
    for a,b in zip(xs,xs[1:]):
        if b<=WIDTH:
            continue
        for v in (d,Q('.95'),Q('.9')):
            row=sorted(t for t,y in plain if v==y)
            sub=[t for t in row if t<=a]
            sup=[t for t in row if t>=b]
            if not sub or not sup:
                continue
            l,r=max(sub),min(sup)
            floor=interval_lower(price(l,v),price(r,v),envelope((l,r,v,v),0),r-l)
            value=interval_lower(floor,threshold,envelope((a,b,v,Q(1)),1),1-v)
            if value>=threshold:
                break
        else:
            residual.append((a,b))
    print('strip residuals',residual,flush=True)
    return residual


def cover(target):
    assert __debug__ and target<LEVEL
    band()
    residual=strip(target)
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    focus=[c for c in interior if c[1]>WIDTH]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162 and len(focus)==904
    weak=replay(0,32,target,focus,target=target)
    for cell in weak:
        print(*map(str,cell),flush=True)
    assert not residual and not weak
    print('angular passed',target,flush=True)


if __name__=='__main__':
    cover(Q('.44862'))
