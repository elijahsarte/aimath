"""Stress the last exceptional-color step after other crossings were spent."""
from itertools import combinations, combinations_with_replacement, product

def match(rows):
    return any(len(set(p))==len(p) for p in product(*rows))

tested=failed=0
for n in range(3,7):
    options=[set(c) for c in combinations(range(n),3)]
    for rows in combinations_with_replacement(options,3):
        assert match(rows)
        tested+=1
    pairs=[set(c) for c in combinations(range(n),2)]
    for rows in combinations_with_replacement(pairs,3):
        bad=not match(rows)
        assert bad==(rows[0]==rows[1]==rows[2])
        failed+=bad
print(tested,'three-choice triples;',failed,'two-choice failures')
