"""Exact finite graph checks, independent of Lean; no external dependencies."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
from time import perf_counter


def overfull_witness(n, edges, d):
    # Even sets cannot exceed their capacity by the degree sum identity.
    em = [(1 << a) | (1 << b) for a, b in edges]
    for mask in range(1, 1 << n):
        size = mask.bit_count()
        if size % 2 and sum(mask & e == e for e in em) > d * (size // 2):
            return mask
    return None


def edge_coloring(n, edges, k):
    """Complete backtracking with MRV and color-permutation symmetry breaking."""
    used = [0] * n
    colors = [-1] * len(edges)
    all_colors = (1 << k) - 1

    def search(remaining, palette):
        if not remaining:
            return True
        best = None
        for i in remaining:
            a, b = edges[i]
            opts = all_colors & ~(used[a] | used[b])
            # Only the first unused global color need be tried.
            opts &= (1 << min(k, palette + 1)) - 1
            if not opts:
                return False
            if best is None or opts.bit_count() < best[0]:
                best = (opts.bit_count(), i, opts)
                if best[0] == 1:
                    break
        _, i, opts = best
        a, b = edges[i]
        tail = tuple(j for j in remaining if j != i)
        while opts:
            bit = opts & -opts
            opts ^= bit
            c = bit.bit_length() - 1
            used[a] |= bit
            used[b] |= bit
            colors[i] = c
            if search(tail, max(palette, c + 1)):
                return True
            used[a] ^= bit
            used[b] ^= bit
            colors[i] = -1
        return False

    return tuple(colors) if search(tuple(range(len(edges))), 0) else None


def verify_coloring(n, edges, k, colors):
    if len(colors) != len(edges):
        return False
    used = [set() for _ in range(n)]
    for (a, b), c in zip(edges, colors):
        if not 0 <= c < k or c in used[a] or c in used[b]:
            return False
        used[a].add(c)
        used[b].add(c)
    return True


def run(max_n):
    result = []
    for n in range(max_n + 1):
        pairs = list(itertools.combinations(range(n), 2))
        row = dict(n=n, labeled_graphs=0, eligible=0, colorable=0, overfull=0,
                   counterexamples=0, witnesses_verified=0)
        for mask in range(1 << len(pairs)):
            row['labeled_graphs'] += 1
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            deg = [0] * n
            for a, b in edges:
                deg[a] += 1
                deg[b] += 1
            d = max(deg, default=0)
            if 3*d <= n:
                continue
            row['eligible'] += 1
            witness = overfull_witness(n, edges, d)
            coloring = edge_coloring(n, edges, d)
            if coloring is not None:
                if not verify_coloring(n, edges, d, coloring):
                    raise RuntimeError('Invalid coloring certificate')
                row['colorable'] += 1
                row['witnesses_verified'] += 1
            if witness is not None:
                S = {v for v in range(n) if witness >> v & 1}
                if sum(a in S and b in S for a, b in edges) <= d * (len(S)//2):
                    raise RuntimeError('Invalid overfull certificate')
                row['overfull'] += 1
                row['witnesses_verified'] += 1
            if (coloring is not None) == (witness is not None):
                row['counterexamples'] += 1
                raise RuntimeError(f'Unexpected conjecture violation: n={n}, edges={edges}, d={d}, coloring={coloring}, witness={witness}')
        result.append(row)
        print(json.dumps(row), flush=True)
    return result


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--max-n', type=int, default=6)
    p.add_argument('--output', type=Path)
    a = p.parse_args()
    if not 0 <= a.max_n <= 8:
        p.error('max-n must be in [0,8]; n=8 is very expensive')
    start = perf_counter()
    rows = run(a.max_n)
    report = {'revision':'R01','kind':'Python computational result, not Lean theorem',
              'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'orders':rows,'seconds':round(perf_counter()-start,3)}
    if a.output:
        a.output.parent.mkdir(parents=True,exist_ok=True)
        a.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print('Verified eligible:',sum(r['eligible'] for r in rows),'counterexamples: 0',flush=True)

if __name__ == '__main__':
    main()
