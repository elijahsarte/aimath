"""Exact FivePairs profile tests at the order, conditional on ordinary sufficiency."""
from collections import Counter
import hashlib
import json
from itertools import combinations
from math import comb

from finite_checks import LEMKE, adjacency, compositions, solver
from nine_checks import DATA, decode_graph6, representatives


def profiles(rows, r, slack):
    n = len(rows)
    near = set(rows[r])
    deep = [i for i in range(n) if i != r and i not in near and not near.intersection(rows[i])]
    if not deep:
        return 'radius2', (), ()
    paths = {i: [(x, a) for x in rows[i] for a in near.intersection(rows[x])] for i in deep}
    ends = {i: {a for x, a in paths[i]} for i in deep}
    if any(len(s) < 2 for s in ends.values()):
        return 'outside', (), ()
    split = all(any(x != y and a != b for x, a in ps for y, b in ps)
                for ps in paths.values())
    tests = []
    check = solver(rows, r, 2)
    for pairs in range(3 if split else 2, 6):
        examined = 0
        for amounts in compositions(pairs, len(deep)):
            examined += 1
            live = {i: c for i, c in zip(deep, amounts, strict=True) if c}
            required = set(live).union(*(rows[i] for i in live))
            empty = {r}
            if pairs >= 3:
                empty.update(*(ends[i] for i in live))
            extra = pairs-1-slack-len(empty)
            if extra < 0 or required & empty:
                continue
            pool = sorted(set(range(n))-empty-required)
            count = 0
            for holes in combinations(pool, extra):
                zero = empty.union(holes)
                row = tuple(0 if i in zero else 1+2*live.get(i, 0) for i in range(n))
                if sum(row) != n+slack+1+pairs or sum((a+1)//2 for a in row) != n+slack+1:
                    raise AssertionError(row)
                tests.append(row)
                count += 1
            if count != comb(len(pool), extra):
                raise AssertionError((count, pool, extra))
        if examined != comb(pairs+len(deep)-1, pairs):
            raise AssertionError(examined)
    if len(set(tests)) != len(tests):
        raise AssertionError('duplicate profile')
    failed = tuple(c for c in tests if not check(c))
    check.cache_clear()
    return 'two_long', tuple(tests), failed


def check_base(rows):
    n = len(rows)
    for r in range(n):
        one = solver(rows, r, 1)
        count = 0
        for c in compositions(n, n):
            if not one(c):
                raise AssertionError((rows, r, c))
            count += 1
        one.cache_clear()
        if count != comb(2*n-1, n):
            raise AssertionError(count)


def verify():
    reps = representatives()
    graphs = [(i, adjacency(8, [(x-1, y-1) for x, y in e])) for i, e in enumerate(LEMKE)]
    for line in DATA.read_text(encoding='ascii').splitlines():
        index, label, _, _ = line.split()
        graphs.append((int(index), adjacency(9, decode_graph6(label))))
    digest = hashlib.sha256()
    for slack in (0, 1):
        records = Counter()
        failures = Counter()
        for index, rows in graphs:
            for r in range(len(rows)):
                category, tests, failed = profiles(rows, r, slack)
                if category == 'outside':
                    raise AssertionError((index, r))
                digest.update(json.dumps([index, rows, r, slack, category, tests, failed],
                                         separators=(',', ':')).encode('ascii'))
                records[len(rows), category] += 1
                records[len(rows), 'profiles'] += len(tests)
                records[len(rows), 'bad_roots'] += bool(failed)
                for c in failed:
                    failures[len(rows), tuple(sorted(c))] += 1
        print(slack, records, failures, flush=True)
    if digest.hexdigest() != "8e0ae3db54cfec96e4aade40211c187380fc1aac10474c7b45c81490fd213a59":
        raise AssertionError("Unexpected graphs, profiles or failures")
    print(digest.hexdigest(), flush=True)
    # representatives() verifies every spanning embedding into a catalogue graph.
    for index, rows in graphs:
        if len(rows) == 8 or index in reps:
            check_base(rows)
    print('Ordinary checks passed on all three eight-vertex graphs and', len(reps), 'representatives.')


if __name__ == '__main__':
    verify()
