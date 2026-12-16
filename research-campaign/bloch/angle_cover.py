"""Full angular subdivision at the raised conditional threshold, serial replay."""
from hybrid import R, THRESHOLD, Q, hybrid, key, read, upper_sqrt
from radius_cover47 import cell_lower, corners, constants, old_records, check_record
from slab_cover import direct
from moving import envelope
from curvature import interpolate
from conditional_cover56 import parity_caps, moments
from circular52 import point_lower52
from moment_curvature48 import cell_lower48

RAISED = Q('.44860164')


def analytic(k, *, threshold=RAISED):
    assert THRESHOLD <= threshold < R
    if k[0] == 0 or k[1] == 1:
        return threshold
    ms = moments(*k)
    return threshold - min(upper_sqrt(cap*(sum(odd[j]*m for j,m in ms.items())+tail))
                        for cap, _, odd, tail in (parity_caps(Q(r,100)) for r in range(76,92,2)))


def tiles():
    assert __debug__ and R == Q('.59') and THRESHOLD < RAISED < R
    constants()
    return direct()[0]


def records():
    plain = old_records()
    for fn in ['radius_cover47_data.json'] + [f'radius_delta{i}.json' for i in range(48,52)]:
        plain.update({key(r):r for r in read(fn)['records']})
    conditional = {}
    for dataset in [read('conditional_cover52_data.json')['records']] + [
            read(f'conditional{i}_data.json') for i in (54,56,57,58,59)]:
        conditional.update({key(r):r for r in dataset})
    return plain, conditional


def replay(target):
    cells = tiles()
    plain, cond = records()
    keys = sorted({k for c in cells for k in corners(c)})
    print("Retained cells and distinct nodes",len(cells),len(keys),flush=True)
    assert set(cond)<=set(keys)
    vals = {k: check_record(plain[k]) if k in plain else Q(-1) for k in keys}
    print("Plain records checked",flush=True)
    def weak():
        return [c for c in cells if cell_lower(c,vals)<target]
    def update(fn):
        bad = weak()
        needed = sorted({k for c in bad for k in corners(c)})
        print("Weak rows and nodes",len(bad),len(needed),flush=True)
        for k in needed:
            vals[k]=max(vals[k],fn(k))
    update(analytic)
    def raised(k):
        if k not in cond:
            return Q(-1)
        record = cond[k]
        return hybrid(record) + (RAISED-THRESHOLD)*sum(map(Q,record['lambda']))
    update(raised)
    update(lambda k:point_lower52(plain[k],R) if k in plain else Q(-1))
    # At v=1 the active directions are antipodal for every t. Using
    # the whole interval in v can beat the dual at an interior sample.
    t=Q(83,320)
    d=Q(394997,400000)
    v=Q(794993,800000)
    assert (t,v) in vals and (t,d) in plain and d<v<1
    y=point_lower52(plain[(t,d)],R)
    m=envelope((t,t,d,1),1)
    value=y+(RAISED-y)*(v-d)/(1-d)-m*(v-d)*(1-v)/2
    assert value>Q('.44881391')
    vals[t,v]=max(vals[t,v],value)
    remaining = weak()
    print("Moment check",len(remaining),flush=True)
    scores = sorted((max(cell_lower(c,vals),max(cell_lower48(c,vals),interpolate(c,vals)) if c in remaining else Q(-1)),c) for c in cells)
    print("Outstanding",sum(v<target for v,_ in scores),flush=True)
    print([(float(v),tuple(map(str,c))) for v,c in scores[:16]],flush=True)
    assert scores[0][0]>=target


if __name__ == '__main__':
    replay(Q('.4485655'))
