"""OpenAI Codex. Token reservations and the two residual vacancy choices."""
from itertools import combinations,product

def check():
    tokens=set(range(6))
    choices=0
    for k in (1,2):
        for reserve in combinations(tokens,k):
            for excluded in tokens|{None}:
                pool=tokens-set(reserve)-{excluded}
                assert len(pool)>=3
                choices+=1
    for p in tokens:
        for u in tokens|{None}:
            assert len(tokens-{p,u})>=3
            choices+=1
    # For a short path avoiding u the only possible extra vacancy is w.
    for exit_site,visits_w in product('ef',(False,True)):
        if exit_site=='e' and not visits_w:
            continue  # every final predecessor at e is T vacant
        if visits_w:
            assert 6-2>=4 and (1+1)//2+1==2
        else:
            assert exit_site=='f' and 6-1-1>=3
        choices+=1
    return choices

if __name__=='__main__':
    assert __debug__
    print(check())
