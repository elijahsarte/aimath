"""OpenAI Codex. Finish the small edge counts for two degree-four vertices."""

from collections import Counter, defaultdict
from itertools import islice
from math import ceil, floor, lcm

from dual_four import dual_profiles
from graphs25 import replay
from isolate_nullity import isolate_nullity_lower
from residual_four import patterns
from shape_five import known_degree_case, label_edge_test
from two_four import candidates, conditioned_low_rank, dual, loss, precondition, product, profiles, refine, states, vectors
from walk_four import graphic, refine as walks


def full_stars(m, *, dual_edge_sum=None):
    for profile in profiles(2):
        if sum(i*t for i,t in enumerate(profile)) != 2*m:
            continue
        for _,h,compressed in states(profile):
            if dual_edge_sum is not None and h != dual_edge_sum:
                continue
            for groups in product(*(vectors(t,c,s,(i+m)%2) for i,(t,(c,s)) in enumerate(zip(profile,compressed)))):
                rows = [(i,u) for i, us in enumerate(groups) for u in us]
                surplus, minimum, q, _ = loss(m,rows)
                if 5*surplus < minimum:
                    continue
                degree = [k for k,_ in rows]
                inverse = precondition(rows,m)
                cache = {}
                vs = list(dual(m,rows))
                if not vs:
                    continue
                for fixed in candidates(rows, fixed_per_center=4):
                    q2, residual, s = conditioned_low_rank(degree,fixed,m,q,surplus,inverse,cache)
                    if s >= 0 and refine(q2,residual,s):
                        assert h == (m if dual_edge_sum is None else dual_edge_sum)
                        yield rows, fixed, q2, residual, s, vs


def shapes(m, rows, known, q, residual, surplus):
    remaining = m-len(known)
    scale = lcm(*(x.denominator for x in q))*remaining
    weights = [int(x*scale) for x in q]
    mean = sum(x*d for x,d in zip(weights,residual))//remaining
    by_type = defaultdict(list)
    for i,((d,u),e,w) in enumerate(zip(rows,residual,weights)):
        mark = i if d == 4 else tuple(b for a,b in known if i == a)
        by_type[d,u,e,w,mark].append(i)
    types = [(len(members),e,w,u,d) for (d,u,e,w,_),members in by_type.items()]
    colors = {a:i for i,members in enumerate(by_type.values()) for a in members}
    bases = [[0] * len(types) for _ in types]
    for a,b in known:
        i,j = colors[a],colors[b]
        bases[i][j] += 1
        bases[j][i] += 1
    target = surplus*scale**2
    energy_window = mean, ceil(target), floor(3*target)
    for pattern in patterns([kind[:4] for kind in types], energy_window=energy_window):
        variance = 4*sum(n*(types[i][2]+types[j][2]-mean)**2 for i,j,n in pattern)
        assert target <= variance <= 3*target
        counts = [r[:] for r in bases]
        for i,j,n in pattern:
            counts[i][j] += n
            counts[j][i] += n
        assert all(sum(r)==t*d for r,(t,e,w,u,d) in zip(counts,types))
        yield types, counts


def run(m, *, star_range=None, kernel=None, per_star=False, isolate_kernel=False, symmetric_bound=False, group_bound=False, forced_rank=False):
    if isolate_kernel and m != 27:
        raise ValueError("the isolate kernel reduction is enabled only for the 27-edge replay")
    results = Counter()
    stars = full_stars(m, dual_edge_sum=m) if m in (33, 35) else full_stars(m)
    start = 0
    if star_range is not None:
        start, stop = star_range
        if not 0 <= start < stop:
            raise ValueError("expected a nonempty range of zero-based star indices")
        stars = islice(stars, start, stop)
    for index, (rows,known,q,residual,s,vs) in enumerate(stars, start):
        if per_star:
            previous = results.copy()
            print(m, "starting star", index, flush=True)
        results["stars"] += 1
        row_isolates = sum(d == 0 for d, _ in rows)
        if m == 17:
            assert Counter(rows) == {(0,1):11, (2,1):4, (3,0):6, (4,1):2}
            assert all(Counter(v) == {0:6, 1:17} for v in vs)
        for types,counts in shapes(m,rows,known,q,residual,s):
            results["shapes"] += 1
            weighted = sum(types[i][3]*types[j][3]*v for i,row in enumerate(counts) for j,v in enumerate(row))
            if m == 17:
                assert weighted == 2
            compatible = [w for v in vs for w in dual_profiles(m,tuple(rows),v,weighted)
                          if label_edge_test(rows,w) and not known_degree_case(w)]
            if not compatible:
                continue
            results["duals"] += 1
            minimum_nullity = 0
            if isolate_kernel and row_isolates:
                minimum_nullity = min(isolate_nullity_lower(row_isolates, sum(d == 0 for _,d in profile))
                                      for profile in compatible)
                if minimum_nullity:
                    results["isolate_kernel_shapes"] += 1
            for g in walks(types,counts):
                results["walks"] += 1
                if not graphic(types,g):
                    continue
                results["graphic"] += 1
                n, checks, hits = replay(types,g,kernel,minimum_nullity=minimum_nullity,
                                         symmetric_bound=symmetric_bound, group_bound=group_bound, forced_rank=forced_rank)
                results["graphs"] += n
                results["checks"] += checks
                if hits:
                    results["hits"] += hits
                    print("unresolved", m, rows, types, g, compatible, flush=True)
        if per_star:
            print(m, "completed star", index, dict(results - previous), flush=True)
    if star_range is not None:
        assert results["stars"] == stop-start, (m, star_range, results)
        print(m, "stars", start, stop, dict(results), flush=True)
        return results
    if m == 17:
        assert results == dict(stars=9, shapes=116)
    if m == 18:
        assert results == dict(stars=7, shapes=87, duals=86, walks=18, graphic=11, graphs=11, checks=0)
    if m == 19:
        assert results == dict(stars=205, shapes=39016, duals=12655, walks=15659,
                               graphic=5932, graphs=14657, checks=85)
    if m == 21:
        assert not results
    if m == 25:
        assert results == dict(stars=37, shapes=1691, duals=1634, walks=5861,
                               graphic=5409, graphs=136143, checks=590)
    print(m, dict(results), flush=True)
    return results


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("edges", type=int, nargs="+")
    cli.add_argument("--star-range", type=int, nargs=2, metavar=("START", "STOP"),
                     help="replay the zero-based range [START, STOP) and check its coverage")
    cli.add_argument("--compiled", action="store_true",
                     help="use the existing exact integer C pivot screen")
    cli.add_argument("--per-star", action="store_true",
                     help="report the start and exact completed counts of each indexed star")
    cli.add_argument("--isolate-kernel", action="store_true",
                     help="apply optional exact prefix-rank pruning at 27 edges")
    args = cli.parse_args()
    if args.compiled:
        from tempfile import TemporaryDirectory
        from gram_kernel import ModularKernel

        with TemporaryDirectory(prefix="aimath-hadamard-two-center-") as folder:
            kernel = ModularKernel(folder)
            for m in args.edges:
                run(m, star_range=args.star_range, kernel=kernel, per_star=args.per_star,
                    isolate_kernel=args.isolate_kernel)
    else:
        for m in args.edges:
            run(m, star_range=args.star_range, per_star=args.per_star, isolate_kernel=args.isolate_kernel)
