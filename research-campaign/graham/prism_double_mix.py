"""OpenAI Codex. Mixed direct donors at four holes and two empty exits."""
from collections import Counter
from itertools import product, combinations


def audit():
    result = Counter()
    # Retain two ordinary gateways or one two-exit gateway per outside donor.
    for d in (3,4):
        for size in range(1,2*(5-d)+1):
            for exits in product(('a','b','ab'), repeat=size):
                rows = [(i,) for i,v in enumerate(exits) if v=='ab']
                rows += [p for p in combinations(range(size),2)
                         if all(exits[g]!='ab' for g in p)]
                for profile in product(rows,repeat=5-d):
                    if len(set(sum(profile,()))) != size:
                        continue
                    if d==4:
                        assert 4//2 >= 2
                        result['four'] += 1
                        continue
                    A,B=profile
                    if any(g!=h and set(exits[g]) & set(exits[h]) for g,h in product(A,B)):
                        result['cheap'] += 1
                        continue
                    assert set(''.join(exits[g] for g in A+B)) == set('ab')
                    assert (d-1)//2+1 >= 2
                    for g in range(size):
                        if not any(g in profile[i] and set(profile[1-i])-{g} for i in (0,1)):
                            assert A==B==(g,) and exits[g]=='ab'
                            result['shared'] += 1
                        else:
                            result['restart'] += 1
                    result['three'] += 1
    for x,z in product((0,1),repeat=2):
        if x and z:
            assert (3-1)//2 + 1 == 2
        else:
            assert 5+z-(1-x) <= 5
            assert 6-4-(1-x)-(1-z) <= 1
        result['budgets'] += 1
    return result


if __name__ == '__main__':
    assert __debug__
    print(audit())
