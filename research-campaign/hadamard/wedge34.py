"""OpenAI Codex. Count demanded wedges at the three types of every potential triangle."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def instances():
    kinds=(0,)*2+(1,)*3+(2,)*8+(3,)*10
    rows=json.loads(Path(__file__).with_name('split34.json').read_text())
    assert len(rows)==187
    for L,lists in rows:
        assert len(lists)==23
        assert all(len(r)==(4,2,3,3)[a] for r,a in zip(lists,kinds))
        assert [[sum(r.count(j)for a,r in zip(kinds,lists)if i==a)for j in range(4)]for i in range(4)]==L
        yield L,kinds,lists


def wedge(kinds,lists):
    bound=Counter()
    for i,row in zip(kinds,lists):
        for j,k in combinations(row,2):
            bound[tuple(sorted((i,j,k))),i]+=1
    triangles={triple:min(bound[triple,j]//triple.count(j)for j in set(triple)) for triple,i in bound}
    return sum(triangles.values())


if __name__=='__main__':
    counts=Counter(wedge(k,r) for _,k,r in instances())
    assert counts=={0:44,1:26,2:74,3:29,4:14}
    print(counts)
