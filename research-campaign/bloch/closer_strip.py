"""OpenAI Codex. Price overlaps only on coincident source tiles."""
from itertools import product

from edge_credit import Q, n, key
from far_strip import BASE, state, strip_bounds
from mask_table import instances
from local_price import R
from shape_path import polynomial, bernstein, certify
from strip_cover import paths, move, ctr

PATH = '012101210212'


def crossing_keys(path=PATH, depth=32, families=paths):
    center = state(path)[3]
    left, right = center.lo()-Q(1,2), center.hi()+Q(1,2)
    assert left > 8
    seen = set()
    for path, sign, rot in product(families, (-1,1), (1,2)):
        word0 = tuple(sign*int(s)%3 for s in path)
        v0 = state(word0)
        pos0 = v0[3]*n[rot]
        assert pos0.hi() < left
        for side in (0,1):
            v, word = v0, word0
            drift_sign = None
            previous = pos0
            for _ in range(depth):
                j = ctr(v[:3])[side]
                v = move(v,j)
                word += (j,)
                position = v[3]*n[rot]
                delta = position-previous
                current_sign = 1 if delta.lo() > 0 else -1
                assert current_sign == 1 or delta.hi() < 0
                assert drift_sign is None or drift_sign == current_sign
                drift_sign = current_sign
                previous = position
                if position.lo() <= right and position.hi() >= left:
                    image = tuple((j+rot)%3 for j in word)
                    seen.add(key(image)[0])
            assert (previous.lo() > right if drift_sign == 1
                    else previous.hi() < left)
    return seen


PATHS = (
    '012101210212', '021201210210', '012101201020', '012102102101',
    '021020120212', '012102120212', '021202102102', '021201201021',
)


def intersects(path, keys, min_proj, max_proj, depth=32):
    base = tuple(map(int,path))
    start = state(base)
    for side in (0,1):
        v, word = start, base
        for _ in range(depth+1):
            b = v[3]
            projected = (b*n[1],b*n[2])
            if any(p.lo() <= max_proj and p.hi() >= min_proj for p in projected):
                if key(word)[0] in keys:
                    return True
            j = ctr(v[:3])[side]
            v = move(v,j)
            word += (j,)
        b, step = v[3], move(v,ctr(v[:3])[side])[3]-v[3]
        for rot in (n[1],n[2]):
            p, delta = b*rot, step*rot
            assert ((p.lo() > max_proj and delta.lo() > 0) or
                    (p.hi() < min_proj and delta.hi() < 0))
    return False


def multiple_gain(paths=PATHS):
    records, neighbors = instances()
    support = set(records)|set(neighbors)
    assert max(x*x+3*y*y for x,y,*_ in support) < 256
    old = crossing_keys()
    new = crossing_keys(families=paths)
    cuts = []
    total = Q(0)
    for path in paths:
        center = state(path)[3]
        assert center.lo() > Q('8.99999') and center.hi() < Q('9.00001')
        if intersects(path, old, -Q(7,2), Q(7,2)):
            print('Excluded due to old overlap',path,flush=True)
            continue
        assert not intersects(path,new,Q('8.49999'),Q('9.50001'))
        interval, mass, overlap = strip_bounds(path=path, closest=8, overlap_keys=old,
                                              with_upper=True)
        variation, upper = interval
        assert overlap == 0
        size = Q(int(10**6*variation/(2*R*mass)),10**6)
        weights = [*BASE, size*10**6]
        det, diff = polynomial(weights,(8,0,0))
        assert all(c.sign()>0 for c in bernstein(det))
        certify(bernstein(diff))
        w = 1-R*size*size
        assert 0 < size and w > 0 and 1/w > R and 2*R-1 > R*R*size*size
        extra = 6*(size*variation-(1/w-1)*mass)
        print(path,float(size),*(float(v) for v in (variation,upper,mass,extra)),flush=True)
        assert all(hi < variation or upper < lo for lo,hi in cuts)
        assert extra > 0
        cuts.append(interval)
        total += extra
    assert len(cuts) >= 3
    return total


if __name__ == '__main__':
    assert __debug__
    value = multiple_gain()
    print(float(value),flush=True)
    assert value > Q(43,10**15)
