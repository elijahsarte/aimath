"""Exact separators and occupied final neighbors of the FivePairs catalogue."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from five_pairs import profiles
from finite_checks import LEMKE, adjacency, solver
from nine_checks import DATA, decode_graph6


def separations(rows, r, i):
    """Enumerate every minimal-size vertex cut up to size three."""
    pool = sorted(set(range(len(rows))) - {r, i})
    for k in range(4):
        cuts = []
        for cut in combinations(pool, k):
            reached = {i}
            todo = [i]
            while todo:
                for v in rows[todo.pop()]:
                    if v not in cut and v not in reached:
                        reached.add(v)
                        todo.append(v)
            if r not in reached:
                cuts.append((cut, sorted(reached)))
        if cuts:
            return k, cuts
    return 4, []


def verify():
    graphs = [(i, adjacency(8, [(x-1, y-1) for x, y in e])) for i, e in enumerate(LEMKE)]
    for line in DATA.read_text(encoding='ascii').splitlines():
        index, label, _, _ = line.split()
        graphs.append((int(index), adjacency(9, decode_graph6(label))))
    digest = sha256()
    totals = Counter()
    for index, rows in graphs:
        n = len(rows)
        for r in range(n):
            kind, tested, failed = profiles(rows, r, 0)
            if kind == 'radius2':
                continue
            if kind != 'two_long':
                raise ValueError(kind)
            deep = [i for i in range(n) if i != r and i not in rows[r]
                    and not set(rows[i]).intersection(rows[r])]
            cuts = {i: separations(rows, r, i) for i in deep}
            k = min(s for s, _ in cuts.values())
            totals[n, 'roots', k] += 1
            totals[n, 'tests', k] += len(tested)
            if failed:
                totals[n, 'fail roots', k] += 1
            cases = []
            for c in failed:
                sources = [i for i, m in enumerate(c) if m >= 2]
                pairs = sum(m//2 for m in c)
                bound = min(cuts[i][0] for i in sources)
                finals = []
                for a in sorted(rows[r]):
                    hit = solver(rows, a, 2)
                    if hit(c):
                        finals.append(a)
                    hit.cache_clear()
                if bound not in (2, 3) or pairs not in (4, 5) or len(finals) < 2:
                    raise ValueError((index, r, c, bound, finals))
                totals[n, 'profiles', bound, pairs, len(finals)] += 1
                cases.append((c, sources, finals))
            digest.update(json.dumps([n, index, rows, r, cuts, cases],
                                     separators=(',', ':')).encode('ascii'))
    print(sorted(totals.items()))
    if digest.hexdigest() != "ca54389dc7841663a32cf3ebf019c46e76c0eaadaa5de12a5d2d520a6df2cc86":
        raise ValueError("Separator inventory changed")
    print(digest.hexdigest())


if __name__ == '__main__':
    verify()
