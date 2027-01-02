"""OpenAI Codex. Exact two-group assignments with a vacant gateway."""
from itertools import combinations_with_replacement, product, combinations

def offer(rows,g):
    for i,row in enumerate(rows):
        if g not in row:
            continue
        for options in product(*(set(x)-{g} for x in rows[:i]+rows[i+1:])):
            if sum((options.count(u)+int(u!='w'))//2 for u in 'abw')>=2:
                if options.count('w')>=2:
                    assert sum('w' in x for x in rows)>=2
                return True
    return False

def run():
    cases=assignments=0
    for rows in [*combinations_with_replacement(('aw','bw','ab'),4),
                 ('aw','aw','aw','b'),('bw','bw','bw','a')]:
        if any(all(g not in row for row in rows) for g in 'ab'):
            continue
        cases+=1
        assert all(offer(rows,g) for g in 'ab')
        for p in product(*(set(x)-{'w'} for x in rows)):
            if len(set(p))<2:
                continue
            assignments+=1
            eligible=[i for i,x in enumerate(p) if p.count(x)>=2]
            assert any(len({p[k] for k in range(4) if k not in ij})==2
                       for ij in combinations(eligible,2))
    print(cases,assignments)

if __name__=='__main__':
    assert __debug__
    run()
