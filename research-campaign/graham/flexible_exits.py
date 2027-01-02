"""OpenAI Codex. Exhaust the two-offer allocation and exceptional landing."""
from itertools import combinations, combinations_with_replacement, product

def check():
    rows=exceptional=0
    for m in range(2,9):
        choices=list(combinations(range(m),2))
        for a,q in ((0,2),(1,3)):
            # By relabeling, the only possible vacancy is gateway zero.
            for offers in combinations_with_replacement(choices,q):
                rows+=1
                def price(p):
                    costs=[]
                    for i in set(p):
                        units=[1]*(i>=a)+[3]*p.count(i)
                        costs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                    return sum(sorted(costs)[:2]) if len(costs)>=2 else 99
                assert min(map(price,product(*offers)))<=8+2*a
        for s in (0,1):
            for other in product((0,1),repeat=m-1):
                for i in range(m):
                    # Emitter is gateway zero. Transfer from a different branch.
                    price=9-s-(other[i-1] if i else 0)
                    assert price<=9 and (s==0 or price<=8)
                    exceptional+=1
    return rows,exceptional

if __name__=='__main__':
    assert __debug__
    print(check())
