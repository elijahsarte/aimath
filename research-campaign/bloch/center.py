"""Optimize imaginary shifted target center subject to exact minimum constraints."""
from angular_shift import Q, THRESHOLD, read, s, constants, valid


def floor_data():
    data = read("shifted_circle52.json")
    rows = data["records"]
    assert __debug__ and s.GRID == data["grid"] == 64
    assert s.A0[0] == 0 and s.A0[1] > 0 and s.S == Q('.59')
    assert THRESHOLD == Q('.4485705') and s.TARGET == Q('.4486')
    assert [r['i'] for r in rows] == list(range(4*s.GRID))
    floor = s.TARGET + s.curvature() / (8*s.GRID**2)
    values = [(floor, Q(row['lambda'])) for row in rows]
    assert all(l >= 0 for _,l in values)
    return values


def ranges(values, limits, target):
    rows = []
    for i,(v,l) in enumerate(values):
        margin = max((c-target)*w*w/8 for c,w in [limits[i-1],limits[i]])
        rows.append((v-target-margin, l, s.geometry(i)[0][1]))
    return rows


def feasible(rows, delta):
    # Seek c'=c−i*offset.
    low, high = Q(-1), Q(1)
    for x,l,y in rows:
        if y>0:
            low=max(low,(l*delta-x)/y)
        elif y<0:
            high=min(high,(l*delta-x)/y)
        elif x<l*delta:
            return None
    if low<=high:
        return (low+high)/2


def reprice(values, offset):
    return [(v+offset*s.geometry(i)[0][1],l) for i,(v,l) in enumerate(values)]


def optimum(values, limits, target):
    rows = ranges(values, limits, target)
    low, high = 0, 1000000
    while high>low+1:
        m=(low+high)//2
        if feasible(rows,Q(m,10**9)) is not None:low=m
        else:high=m
    delta = Q(low,10**9)
    offset = feasible(rows,delta)
    assert offset is not None and valid(reprice(values,offset),limits,target,THRESHOLD+delta)
    return THRESHOLD + delta, offset


if __name__ == "__main__":
    values = floor_data()
    limits = [constants(i) for i in range(len(values))]
    for t in map(Q, [".448565",".44858",".4486"]):
        threshold, offset = optimum(values, limits, t)
        print(t, float(threshold), float(offset), flush=True)
    assert s.C0 == (Q(0),Q('.151'))
    assert valid(reprice(values,Q('.00187')),limits,Q('.4486'),Q('.44857182'))
