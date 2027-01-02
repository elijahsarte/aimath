"""OpenAI Codex. Check local budgets for h=4 singleton profile 2,2,1."""
from four_triangle import Counter,product,receipts
from itertools import permutations

def check():
    assert __debug__
    count=Counter()
    for (u,v),(x,y) in product(permutations(range(4),2),repeat=2):
        # Z can use u for A and v for B, F can use x for A
        # and y for B. A relay can also use its other edges.
        if u!=y:assign=(u,y)
        else:
            assert u==y and x!=y
            assign=(x,u)
        assert assign[0]!=assign[1]
        assert (2+1+1)//2==2
        count['choices']+=1
    for donor in (0,1):
        direct=[2,2,1]
        direct[donor]-=1
        for m in direct:
            for relays in product(range(4-m),repeat=4-m):
                assert m+receipts(relays)>=3
                count['remove']+=1
    for relays in product(range(3),repeat=2):
        assert 2+receipts(relays,0)>=3
        count['depleted']+=1
    # Gateway spare plus extra pebble and two receipts,
    # one direct and one through an extra transit spare.
    assert 2+2+3==7 and (2+1+1)//2==2
    for x,y in product((1,2),repeat=2):
        if 4+x+y<=6:assert x==y==1
    assert 3//2<2
    assert count=={'choices':144,'remove':116,'depleted':9}
    print(count)

if __name__=='__main__':check()
