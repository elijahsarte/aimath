"""OpenAI Codex. Partially condition two degree-four vertices."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm

from conditioned_gram import conditioned
from degree_four import profiles, states
from edge_energy import loss, product, vectors
from one_four import dual, picks, refine
from shape_four import solve


def candidates(rows, fixed_per_center=2):
    centers = len(rows) - 2, len(rows) - 1
    groups = defaultdict(list)
    for i, (d, u) in enumerate(rows[:-2]):
        if d:
            groups[d, u].append(i)
    counts = [len(group) for group in groups.values()]
    doubles = [d >= 2 for d, _ in groups]
    for adjacent in (False, True):
        k = fixed_per_center - int(adjacent)
        for first in picks(counts, k):
            overlap_limits = [a if can_share else 0 for a, can_share in zip(first, doubles)]
            for shared in range(k + 1):
                for overlap in picks(overlap_limits, shared):
                    for second_only in picks([a-b for a, b in zip(counts, first)], k-shared):
                        fixed = [centers] if adjacent else []
                        for members, a, b, c in zip(groups.values(), first, overlap, second_only):
                            fixed.extend((v, centers[0]) for v in members[:a])
                            fixed.extend((v, centers[1]) for v in members[:b] + members[a:a+c])
                        yield fixed


def precondition(rows, m):
    degrees = [d for d, _ in rows]
    reciprocal = [Fraction(1, 24-4*d) for d in degrees]
    x, y, z = (sum(w * d**k for w, d in zip(reciprocal, degrees)) for k in range(3))
    z += Fraction(m, 4)

    def inverse(vector):
        f = sum(a*b for a, b in zip(reciprocal, vector))
        k = sum(a*b*d for a, b, d in zip(reciprocal, vector, degrees))
        u = (f*z-y*k) / ((1-x)*z+y*y)
        v = (k+y*u) / z
        return [a * (b+u-d*v) for a,b,d in zip(reciprocal, vector, degrees)]

    return inverse


def conditioned_low_rank(degrees, known, m, q, surplus, inverse, cache):
    degree_weights = [Fraction(d,m) for d in degrees]
    mean = sum(v*w for v,w in zip(q,degree_weights))
    rhs = [q[a]+q[b]-mean for a,b in known]
    images = []
    means = []
    for edge in known:
        if edge not in cache:
            vector = [int(i in edge)-w for i,w in enumerate(degree_weights)]
            image = inverse(vector)
            cache[edge] = image, sum(v*w for v,w in zip(image,degree_weights))
        image, image_mean = cache[edge]
        images.append(image)
        means.append(image_mean)
    rows = [[image[a]+image[b]-means[j]+Fraction(m*(i == j)-1,4*m)
             for j,image in enumerate(images)] for i,(a,b) in enumerate(known)]
    scale = lcm(*(value.denominator for row in rows for value in row),
                *(value.denominator for value in rhs))
    numerators, determinant = solve([[int(value*scale) for value in row] for row in rows],
                                    [int(value*scale) for value in rhs])
    coefficients = [Fraction(value, determinant) for value in numerators]
    new_q = tuple(x-sum(v[j]*c for v,c in zip(images,coefficients)) for j,x in enumerate(q))
    counts = Counter(i for edge in known for i in edge)
    residual = [d-counts[i] for i,d in enumerate(degrees)]
    assert all(d+e <= 6 for d,e in zip(degrees,residual))
    return new_q, residual, surplus-sum(a*b for a,b in zip(rhs,coefficients))


def run():
    seen = Counter()
    survivors = Counter()
    checked = 0
    for profile in profiles(2):
        for m,h,compressed_rows in states(profile):
            for groups in product(*(vectors(t,c,s,(i+m)%2)
                                    for i,(t,(c,s)) in enumerate(zip(profile,compressed_rows)))):
                rows = [(i,u) for i, us in enumerate(groups) for u in us]
                surplus, minimum, q, _ = loss(m,rows)
                if 5*surplus < minimum:
                    continue
                seen[m,h] += 1
                d = [k for k,_ in rows]
                r = [4*u-1 for _,u in rows]
                inverse = precondition(rows,m)
                cache = {}
                for known in candidates(rows):
                    new_q, residual, s = conditioned_low_rank(d,known,m,q,surplus,inverse,cache)
                    if checked < 128:
                        assert (new_q, residual, s) == conditioned(d,known,r)
                        checked += 1
                    if s >= 0 and refine(new_q,residual,s):
                        survivors[m,h] += 1
                        if any(dual(m,rows)):
                            survivors[m,h,"dual"] += 1
    assert checked == 128
    assert sum(seen.values()) == 414
    assert sum(v for k,v in survivors.items() if len(k)==2) == 2991
    assert sum(v for k,v in survivors.items() if len(k)==3) == 2748
    assert {k[:2] for k in survivors if len(k)==3} == {
        (17,17), (18,18), (19,19), (21,21), (23,23), (24,24), (25,25),
        (27,27), (28,28), (29,29), (30,30), (31,31), (32,32), (33,29),
        (33,33), (34,34), (35,31), (35,35),
    }
    print(sum(seen.values()), sorted(seen.items()), flush=True)
    print(sum(survivors.values()), sorted(survivors.items()), flush=True)


if __name__ == "__main__":
    run()
