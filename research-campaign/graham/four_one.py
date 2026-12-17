"""OpenAI Codex. Three gateway assignments at four holes, one exit."""
from itertools import combinations_with_replacement,product,combinations

def solve(rows,suffix=None):
    for choice in product(*rows):
        emit={g:(choice.count(g)+(g=='g'))//2 for g in 'abg'}
        if suffix:
            if not emit[suffix]:
                continue
            emit[suffix]-=1
        if sum(emit.values())>=2:
            return True
    return False

def run():
    cases=rare=0
    for rows in combinations_with_replacement(('ab','ag','bg'),5):
        if len(set(rows))==1:
            continue
        assert all(solve(rows,g) for g in 'abg' if sum(g in r for r in rows)>=2 or g=='g')
        for g in 'ab':
            if sum(g in r for r in rows)==1:
                rest=tuple(r for r in rows if g not in r)
                assert len(set(rest))==1 and 'g' in rest[0]
                rare+=1
        assert any(solve(t) for t in combinations(rows,3))
        cases+=1
    print(cases,rare)

if __name__=='__main__':
    assert __debug__
    run()
