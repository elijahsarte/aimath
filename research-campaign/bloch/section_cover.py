"""OpenAI Codex. Conditional exact angular replay using a higher antipodal threshold."""
from functools import lru_cache
from angular_sections import in_strip, tiles, corners, WITNESS, records
from angular_sections import cell_lower, moving, check_record, neighborhood, bridge
from angular_sections import point_lower52, R, Q, reprice
from section_derivative_disk import LIFT, verify
from section_double_zero import RAISED
from moving import envelope
from quadratic_bridge import third_cap, interval_lower


def cubic_floor(left,right,a,anchor,k,threshold):
    assert 0<=left<=right<=a and a>0 and k>=0
    b=(anchor-threshold)/a**2-k*a/6
    tests=[left,right]
    if k and left < -4*b/k < right:
        tests.append(-4*b/k)
    return min(threshold+t*t*(b+k*t/6) for t in tests)


def replay(start,stop,threshold,focus=None,*,target=WITNESS[0],reflected=False):
    assert __debug__ and 0 <= start < stop <= 32
    assert WITNESS[0] <= target <= threshold
    interior = sorted(c for c in tiles() if not in_strip(c))
    assert len(interior)==len(set(interior))==1162
    cells = {c:i%32 for i,c in enumerate(interior) if start<=i%32<stop}
    if focus is not None:
        assert set(focus)<=set(cells)
        cells = {c:cells[c] for c in focus}
    nodes = sorted({k for c in interior for k in corners(c)})
    assert len(nodes)==1428
    plain,conditional = records()
    values = {}

    def init(keys):
        for k in keys:
            if k not in values:
                t,v = k
                values[k] = threshold if t==0 or v==1 else (
                    check_record(plain[k]) if k in plain else Q(-1))

    @lru_cache(None)
    def price(k):
        raw=point_lower52(plain[k],R) if k in plain else Q(-1)
        # Avoid relying on any increase of the old strip prices.
        return reprice(k,raw,conditional.get(k),threshold,Q(2))

    def score(c):
        value=cell_lower(c,values)
        return max(value,moving(c,values)) if value<target else value

    todo = list(cells)
    def next_round():
        todo[:]=[c for c in todo if score(c)<target]
        keys=sorted({k for c in todo for k in corners(c)})
        print('remaining',len(todo),len(keys),flush=True)
        return keys

    print('cells',len(cells),flush=True)
    init(sorted({k for c in cells for k in corners(c)}))
    for k in next_round():
        values[k]=max(values[k],reprice(k,values[k],conditional.get(k),threshold,Q(2)))
    for k in next_round():
        values[k]=max(values[k],price(k))
    for _ in range(2):
        keys=next_round()
        init(neighborhood(nodes,keys))
        for k in keys:
            values[k]=max(bridge(k,values,axis) for axis in (0,1))
    next_round()
    if focus is None:
        return todo
    coordinates=set(plain)|set(conditional)
    extra=set()
    for c in todo:
        left,right,bottom,top = c
        if right > Q('.04'):
            continue
        options=sorted(a for a,v in coordinates if v==bottom and right<=a<=Q('.06')
                       and ((a,top) in coordinates or top==1))
        order=sorted(options,key=lambda a:abs(a-max(Q('.00825'),right)))
        for a in order[:5]:
            # Interpolate in v before using the horizontal zero-slope bridge.
            floor=interval_lower(price((a,bottom)),price((a,top)),
                                 envelope((a,a,bottom,top),1),top-bottom)
            if reflected:
                from inverse_hermite import hermite_floor, fourth_cap
                lower=hermite_floor(left,right,a,floor,fourth_cap(a,bottom,top),threshold)
            else:
                lower=cubic_floor(left,right,a,floor,third_cap(a,bottom,top),threshold)
            if lower>=target:
                extra.add(c)
                break
    todo[:]=[c for c in todo if c not in extra]
    print('uniform',len(extra),flush=True)
    return todo


def run():
    assert __debug__
    verify()
    assert LIFT>RAISED
    weak=replay(2,32,RAISED)
    assert len(weak)==17
    for cell in weak:
        print('residual',*map(str,cell),flush=True)
    assert not replay(2,32,LIFT,weak)
    print('All 1088 interior cells in sections 2 through 31 passed',WITNESS[0],flush=True)


if __name__=='__main__':
    run()
