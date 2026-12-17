"""OpenAI Codex. Reserve a triple after routing via two distinct last gateways."""
from itertools import combinations,combinations_with_replacement,permutations
from collections import Counter
def audit():
    counts=Counter()
    for rows in combinations_with_replacement(tuple(combinations(range(3),2)),5):
        deg=[sum(i in row for row in rows) for i in range(3)]
        for a,b in combinations(range(3),2):
            c=3-a-b
            feasible=any(a in rows[i] and b in rows[j] and all(c in rows[k] for k in range(5) if k!=i and k!=j)
                         for i,j in permutations(range(5),2))
            assert feasible==(deg[c]>=3 and deg[a]>0 and deg[b]>0)
            counts[feasible]+=1
        if min(deg)>=3:
            for i,row in enumerate(rows):
                if max(deg[t] for t in row)!=4:
                    continue
                rest=rows[:i]+rows[i+1:]
                for e in range(3):
                    assert any(all(e in rest[j] or f in rest[j] for j in range(4))
                               and e in rest[k] and all(f in rest[j] for j in range(4) if j!=k)
                               for f in range(3) if f!=e for k in range(4))
    assert sum(counts.values())==63
    return counts
if __name__=='__main__':
    print(audit())
