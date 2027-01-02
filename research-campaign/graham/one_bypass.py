"""OpenAI Codex. Five rows into two exits via two live sites and one vacancy."""
from itertools import combinations_with_replacement,product
from functools import lru_cache

@lru_cache(None)
def test(rows,end):
    for selection in product(*rows):
        counts=[selection.count(v) for v in range(4)]
        red=(1+counts[0])//2+counts[2]//2+int(end==0)
        blue=(1+counts[1])//2+counts[3]//2+int(end==1)
        if red//2+blue//2+int(end==2)>=2:
            return True
    return False

def audit():
    fail=[]
    for rows in combinations_with_replacement(((0,1),(0,3),(1,2)),5):
        if len(set(rows))==1:
            continue
        if not any(all(test(rows[:i]+rows[i+1:],e) for e in range(3)) for i in range(5)):
            fail.append(rows)
    return fail
if __name__=='__main__':
    assert not audit()
    print('PASS 18 mixed multisets')
