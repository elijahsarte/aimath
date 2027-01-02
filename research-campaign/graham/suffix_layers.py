"""OpenAI Codex. Exhaust the simultaneous row assignments for twin suffixes."""
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter
from exit_choice import works

def replay():
    counts=Counter()
    for rows in combinations_with_replacement(tuple(combinations(range(3),2)),5):
        deg=tuple(sum(i in r for r in rows) for i in range(3))
        if tuple(sorted(deg,reverse=True))!=deg:
            continue
        high,second,low=deg
        assert high>=4 and second>=3
        # A single selected source is used for all nonconstant row systems.
        allowed=[i for i,r in enumerate(rows) if 0 in r and
                 all(works(rows[:i]+rows[i+1:],-1,e) for e in range(3))]
        if low:
            assert allowed
        else:
            assert deg==(5,5,0)
            allowed=list(range(5))
        for i in allowed:
            for u,v in combinations(range(3),2):
                if not deg[v]:
                    continue
                w=3-u-v
                if deg[w]>=3:
                    assert any(u in rows[j] and v in rows[k] and all(
                        w in rows[t] for t in range(5) if t not in (j,k))
                        for j,k in permutations(range(5),2))
                    counts['reserve']+=1
                    continue
                assert (u,v)==(0,1)
                for ta,tb,tx,da,db in product((0,1),repeat=5):
                    # t=occupied, d=dirty suffix. Four other holes already charged.
                    if 3-ta-tb-tx+da+db > (2 if low else 3):
                        continue
                    if high==5 and ta or second==5 and tb:
                        continue
                    if ta and tx or tb and tx and second>=4 and 1 in rows[i]:
                        continue
                    if not low and not tx:
                        continue
                    ok=False
                    for a,spare,dirty in [(0,ta,da),(1,tb,db)]:
                        if dirty:
                            continue
                        b=1-a
                        # Three rows via a, one via b and optionally the
                        # selected source pair transferred at its own site.
                        for k in range(5):
                            if b not in rows[k]:
                                continue
                            possible=[j for j in range(5) if j!=k and a in rows[j]]
                            if spare and len(possible)>=3:
                                ok=True
                            if tx and i in possible and len(possible)>=4:
                                ok=True
                    assert ok,(deg,rows,i,ta,tb,tx,da,db)
                    counts['double suffix']+=1
    return counts
if __name__=='__main__':
    print(replay())
