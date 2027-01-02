"""OpenAI Codex. Exhaust degree and odd-set requirements under tip permutations."""
from itertools import combinations
from collections import Counter
from cyclic import partitions
from ctypes import c_int, CDLL, POINTER
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess


def covers(k, p, stats):
    n = len(p)
    pairs = list(combinations(range(n), 2))
    full = (1 << len(pairs))-1
    stars = [sum(1 << a for a,e in enumerate(pairs) if i in e) for i in range(n)]
    rows = [(stars[i], n-1+x-k) for i,x in enumerate(p)]
    for s in range(2, n+1):
        for subset in combinations(range(n), s):
            mask = sum(1 << a for a,(i,j) in enumerate(pairs) if i in subset and j in subset)
            cost = mask.bit_count() + (sum(p[i] for i in subset) if s%2 == 0 else 0)
            rows.append((mask, cost-k*(s//2)))
    rows = [(mask,b) for mask,b in rows if b>0]
    seen = set()
    def visit(holes):
        if holes in seen:
            return
        seen.add(holes)
        best = None
        for mask, b in rows:
            if (mask & holes).bit_count() < b:
                if best is None or (mask & ~holes).bit_count() < best.bit_count():
                    best = mask & ~holes
        if best is None:
            stats['graphs'] += 1
            yield [e for i,e in enumerate(pairs) if (full ^ holes) >> i & 1]
            return
        assert best
        adj = [0]*n
        for a,(i,j) in enumerate(pairs):
            if (holes >> a)&1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        sig = list(zip(p,adj))
        done = set()
        while best:
            bit = best & -best
            best ^= bit
            i,j = pairs[bit.bit_length()-1]
            key = tuple(sorted((sig[i],sig[j])))
            if key in done:
                stats['twins'] += 1
                continue
            done.add(key)
            yield from visit(holes | bit)
    yield from visit(0)
    stats['nodes'] += len(seen)


def paint(k, p, edges, solver):
    n, m = len(p), len(edges)
    assert k == n-1 and 1 <= n <= 8
    raw = (c_int*m)()
    attempts = solver(n,(c_int*n)(*p),m,(c_int*(2*m))(*(x for e in edges for x in e)),raw)
    assert attempts > 0, (p,edges)
    word = []
    for (i,j),bit in zip(edges,raw,strict=True):
        assert bit>0 and bit.bit_count()==1
        word.append((i,j,bit.bit_length()-1))
    assert sorted((i,j) for i,j,c in word) == edges
    used = [set(range(sum(p[:i]),sum(p[:i+1]))) for i in range(len(p))]
    assert sum(p) <= k and min(p) >= 0
    for i,j,c in word:
        assert 0 <= c < k and c not in used[i] and c not in used[j]
        used[i].add(c)
        used[j].add(c)
    return len(word)+sum(p)


def audit(n,k,solver):
    stats = Counter()
    for c in range(k+1):
        for p in partitions(c,n,k):
            stats['ports'] += 1
            for edges in covers(k,p,stats):
                stats['edges'] += paint(k,p,edges,solver)
    print(n,k,stats,flush=True)
    return stats


if __name__ == '__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/'witness.so'
        subprocess.run(['g++','-fPIC','-shared','-Wall','-Wextra','-Werror','-O3','-std=c++17',
                        str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        solver = CDLL(str(lib)).color_shore
        solver.argtypes = [c_int,POINTER(c_int)]*2+[POINTER(c_int)]
        solver.restype = c_int
        for n in range(1,9):
            audit(n,n-1,solver)
