"""OpenAI Codex. Integral bounded circulation for simultaneous cuts."""
from collections import Counter, defaultdict
from itertools import product


def circulation(bounds):
    residual = defaultdict(Counter)
    balance = Counter()
    def arc(u, v, c):
        residual[u][v] += c
        residual[v][u] += 0
    for u, v, lo, hi in bounds:
        if hi < lo:
            return False
        balance[u] -= lo
        balance[v] += lo
        arc(u, v, hi-lo)
    need = 0
    for v, b in balance.items():
        if b > 0:
            arc('start', v, b)
            need += b
        elif b < 0:
            arc(v, 'stop', -b)
    while need:
        prev = {'start': None}
        queue = ['start']
        for u in queue:
            for v, c in residual[u].items():
                if c and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if 'stop' not in prev:
            return False
        v = 'stop'
        while v != 'start':
            u = prev[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        need -= 1
    return True


def intervals(values):
    runs = []
    for k in values:
        if runs and runs[-1][1]+1 == k:
            runs[-1] = (runs[-1][0], k)
        else:
            runs.append((k, k))
    return runs


def solve(edges, inside, allowed, center=None):
    rows = Counter(i for i, _ in edges)
    cells = Counter((i in inside, j) for i, j in edges)
    sizes = Counter(i in inside for i, _ in edges)
    for s in range(min(sizes[False], sizes[True])+1):
        if center is not None and s not in center:
            continue
        if any((sizes[h]-s) % 2 for h in (False, True)):
            continue
        q = {h: (sizes[h]-s)//2 for h in (False, True)}
        fixed = [('source', h, s, s) for h in q]
        fixed += [(('row', i), ('cell', i in inside, j), 0, 1) for i, j in edges]
        fixed += [(('cell', h, j), ('tip', j), max(0, d-q[h]), d)
                  for (h, j), d in cells.items()]
        fixed += [(('tip', j), 'sink', 0, s) for j in {j for _, j in edges}]
        fixed += [('sink', 'source', 2*s, 2*s)]
        options = []
        for i in rows.keys() | allowed.keys():
            d = rows[i]
            runs = intervals(x for x in range(max(0, d-q[i in inside]), min(d,s)+1)
                             if i not in allowed or s+d-2*x in allowed[i])
            options.append([(i in inside, ('row', i), lo, hi) for lo, hi in runs])
        if any(circulation(fixed+list(bounds)) for bounds in product(*options)):
            return True
    return False
