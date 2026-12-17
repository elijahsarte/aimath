"""OpenAI Codex. Reverse degree compression for star 8 at 27 edges."""
from collections import Counter
from time import monotonic

from functools import lru_cache
from itertools import combinations
from all_masks27 import options, feasible, candidates
from marked_graphs27 import step, graphs
from shape_four import solve
from audit27 import audit as residual_count
from pair_masks27 import ordered
from dual27 import compression, label, patterns, signature
from isolate27 import cliques, isolates
from reverse27 import choices
from two_four_low import dual_profiles, known_degree_case, label_edge_test
from walk_four import graphic

ROW = (4,1,3,13,2)
DUAL = (2,2,7,11,0,1)


def matrices(D, stats):
    for pattern in patterns([(t,i,0,0) for i,t in enumerate(D)]):
        L = [[0]*len(D) for _ in D]
        for i,j,count in pattern:
            L[i][j] += count
            L[j][i] += count
        if signature(D,L)[0] != sum(i*i*n for i,n in enumerate(ROW)):
            continue
        stats['signature'] += 1
        if compression(D,L):
            stats['compression'] += 1
            yield L


PAIRS = tuple(combinations(range(4), 2))
ONES = sum(1 << (5*k) for k in range(6))
HIGH = ONES * 16


@lru_cache(None)
def group_options(n, sums):
    assert n <= 11
    out = []
    for freq in options(n,sums):
        marks = tuple(m for m,t in enumerate(freq) for _ in range(t))
        overlap = sum(sum((m >> i) & (m >> j) & 1 for m in marks) << (5*k)
                      for k,(i,j) in enumerate(PAIRS))
        if ((3*ONES + HIGH - overlap) & HIGH) == HIGH:
            out.append((overlap, marks))
    return out


def simultaneous(g,a,opts):
    groups = ordered(g)
    counts = Counter((i,r) for i,r,_ in g)
    assert tuple(counts[key] for key in groups) == tuple(a)
    def choose(seq,remaining):
        if len(seq)==4:
            yield seq
            return
        for i,p in enumerate(remaining):
            tail = [q for q in remaining[i:]
                    if sum(max(x+y-n,0) for x,y,n in zip(p,q,a))<=3<=sum(map(min,p,q))]
            yield from choose(seq+(p,), tail)
    for seq in choose((),opts):
        data = [(group_options(n,z),key) for key,n,z in zip(groups,a,zip(*seq))]
        if not all(o for o,_ in data):
            continue
        data.sort(key=lambda pair:len(pair[0]))
        picked = []
        def match(h,left):
            if h == len(data):
                if left: return False
                rows = tuple(sorted((i,m,r,(len(r)//2,)*4)
                                    for ((_,(i,r)),marks) in zip(data,picked)
                                    if r for m in marks))
                return feasible(rows)
            for overlap,marks in data[h][0]:
                if ((left + HIGH - overlap) & HIGH) != HIGH:
                    continue
                picked.append(marks)
                if match(h+1,left-overlap):
                    return True
                picked.pop()
            return False
        if match(0,3*ONES):
            return True
    return False


def audit(start,stop):
    rows = tuple((d,label(d)) for d,n in enumerate(ROW) for _ in range(n))
    assert sum(d for d,_ in rows) == 54
    labels = (-1,)*9 + (0,)*14
    compatible = [p for p in dual_profiles(27,rows,labels,0)
                  if label_edge_test(rows,p) and not known_degree_case(p)]
    assert len(compatible) == 1
    assert sorted(compatible[0]) == sorted((label(d),d) for d,n in enumerate(DUAL) for _ in range(n))
    K = [(n,d,0,label(d),d) for d,n in enumerate(DUAL)]
    stats = Counter()
    catalog = list(matrices(DUAL,stats))
    assert stats == {'signature':38,'compression':36}
    assert 0 <= start < stop <= len(catalog)
    for i,L in enumerate(catalog[start:stop],start):
        before = stats['norm']
        for g in choices(DUAL,L):
            stats['norm'] += 1
            if not graphic(K,g):
                continue
            stats['simple'] += 1
            a,opts = isolates(K,g,'match')
            if not opts:
                continue
            stats['one'] += 1
            if not cliques(a,opts,ROW[0]):
                continue
            stats['clique'] += 1
            if simultaneous(g,a,opts):
                stats['graph'] += 1
                found = False
                for rows in candidates(g,a,opts,ROW[0]):
                    found = True
                    stats['markings'] += 1
                    old = stats['graphs']
                    assert not list(step(rows,stats))
                    r = [4*label(len(h))-1 for _,_,h,_ in rows]
                    for E in graphs(rows):
                        C = [[24*(u==v)-1+4*(v in E[u]) for v in range(23)]
                             for u in range(23)]
                        x,N = solve(C,r)
                        delta = 23*N-sum(a*b for a,b in zip(r,x))
                        assert delta != 0 and delta % 1009
                        stats['bareiss'] += 1
                    assert stats['bareiss'] == stats['graphs'] > old
                assert found
        assert stats['norm']-before == residual_count(DUAL,L)
        print(i,stats, flush=True)
    if (start,stop)==(0,36):
        assert stats == dict(signature=38, compression=36, norm=9816, simple=6295,
                             one=4630, clique=1679, graph=4, markings=20,
                             graphs=44, bareiss=44)
    return stats


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument('start',type=int)
    parser.add_argument('stop',type=int)
    args = parser.parse_args()
    start = monotonic()
    print('final',audit(args.start,args.stop),monotonic()-start,flush=True)
