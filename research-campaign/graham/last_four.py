"""OpenAI Codex. Mixed rows after fixing the vacant gateway to the first exit."""
from itertools import combinations_with_replacement,product

def solve(rows,end):
    for p in product(*rows):
        stock=[(p.count(g)+(g!='z'))//2 for g in 'abz']
        if end in 'abz':
            i='abz'.index(end)
            if not stock[i]:
                continue
            stock[i]-=1
        e=stock[0]+stock[2]+(end=='e')
        f=stock[1]+(end=='f')
        if e//2+f//2+(end in 'abzr')>=2:
            return True
    return False

def run():
    for rows in combinations_with_replacement(('ab','az','bz'),5):
        if len(set(rows))==1:continue
        fail=[g for g in 'abz' if not solve(rows,g)]
        good=[i for i in range(5) if all(solve(rows[:i]+rows[i+1:],x) for x in 'efr')]
        if fail:
            assert fail==['z'] and rows.count('ab')==4
        if good:
            if fail:
                assert 0 in good and rows[0]=='ab'
            continue
        assert rows.count('az')>=3 and not fail
        assert all(solve(rows[:i]+rows[i+1:],x) for i,r in enumerate(rows)
                   if r=='az' for x in 'fr')
        other=list(rows)
        other.remove('az')
        assert any(sum(choice.count(g)//2 for g in 'az')>=2 for choice in product(*other))
        other.remove('az')
        assert any((choice.count('a')+1)//2+choice.count('z')//2>=2
                   for choice in product(*other))
    print('PASS 18 mixed multisets')

if __name__=='__main__':
    assert __debug__
    run()
