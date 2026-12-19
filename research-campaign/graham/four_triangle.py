"""OpenAI Codex. Check the (3,1,1) removal and replacement budgets."""
from itertools import product
from collections import Counter

def receipts(xs,depleted=None):
    return sum((m+(v!=depleted))//2 for v,m in Counter(xs).items())

def check():
    assert __debug__
    count=Counter()
    for direct in (1,2):
        n=4-direct
        for relays in product(range(n),repeat=n):
            m=direct+receipts(relays)
            assert m>=3
            for gateways in product(range(m),repeat=m):
                assert receipts(gateways)>=2
                count['removal']+=1
    for relays in product(range(3),repeat=2):
        m=2+receipts(relays,0)
        assert m>=3
        for gateways in product(range(m),repeat=m):
            assert receipts(gateways)>=2
            count['depleted']+=1
    # Number of distinct A sites, outside donor holes, A hole
    # indicator and other blockers after r,a,b,c.
    for sites,outside,a,others in product(range(1,4),range(3),range(2),range(3)):
        if sites+outside+a+others!=2:continue
        assert outside<2
        if others:assert sites==1 and not outside and not a
        if a:assert sites==1 and not outside and not others
        count['blockers']+=1
    # X relay supplemented vertically, common far relay, common
    # gateway with one D transfer and one independent T input.
    assert (2+1+1)//2==2 and (3+1)//2==2
    assert ((2//2)+1)//2==1 and (((1+1)//2+1)//2)==1
    print(count)

if __name__=='__main__':check()
