"""Exact rooted extension witnesses on labelled 4 by 4 cross matrices."""
from itertools import permutations
from collections import Counter

def bit(i,j):
    return 1 << (4*i+j)

rows = [sum(bit(i,j) for j in range(4)) for i in range(4)]
cols = [sum(bit(i,j) for i in range(4)) for j in range(4)]
# p pairs nonedges of the spanning crown, except for the omitted pair u,p[u].
frames = [(sum(bit(i,p[j]) for i in range(4) for j in range(4)
               if i != j and u not in (i,j)), bit(u,p[u]))
          for u in range(4) for p in permutations(range(4))]
assert len(set(frames)) == 96
counts = Counter()
for mask in range(1<<16):
    if min((mask & line).bit_count() for line in rows+cols) < 2:
        continue
    has_cycle = any(mask & c == c for c,e in frames)
    extends = any(mask & (c|e) == c|e for c,e in frames)
    counts[has_cycle,extends] += 1
print(counts)
assert counts == {(True,True):6713,(False,False):378,(True,False):252}
