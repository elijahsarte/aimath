"""Minimal unresolved cross patterns, modulo row, column and side swaps."""
from itertools import permutations
from two_cliques import bit,rows,cols,frames
from collections import Counter

def canonical(m):
    def key(row_order,trans):
        return tuple(sorted(sum(1<<k for k,i in enumerate(row_order)
                                if m & (bit(j,i) if trans else bit(i,j)))
                            for j in range(4)))
    return min(key(p,t) for p in permutations(range(4)) for t in (0,1))

def minimum(m):
    return all((m & line).bit_count() >= 2 for line in rows+cols)

failed = {m for m in range(65536) if minimum(m)
          and not any(m & (c|e) == c|e for c,e in frames)}
mins = {m for m in failed if all(m ^ (1<<i) not in failed
                               for i in range(16) if m & (1<<i))}
assert all(any(m & x == x for x in mins) for m in failed)
print(len(failed),len(mins),Counter(map(canonical,mins)))
assert len(failed) == 630
assert Counter(map(canonical,mins)) == {(3,5,10,12):72,(3,3,12,12):18}
