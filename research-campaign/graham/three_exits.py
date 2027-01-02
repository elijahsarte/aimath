"""OpenAI Codex. Diagnostic of one unprotected exit in a restricted test."""
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache

@lru_cache(None)
def can(rows,spare,end):
    for sel in product(*rows):
        if sum(((int(i!=spare)+sel.count(i))//2+int(end==i))//2 for i in range(3))+int(end==3)>=2:
            return True
    return False

failed=0
for rows in combinations_with_replacement(((0,1),(0,2),(1,2)),5):
    if not any(all(can(rows[:i]+rows[i+1:],s,e) for e in range(4)) for s in range(3) for i in range(5)):
        failed+=1

assert failed==21
print(failed)
