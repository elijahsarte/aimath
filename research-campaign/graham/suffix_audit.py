"""OpenAI Codex. Check the price of using a marked gateway as a suffix."""
from itertools import combinations_with_replacement,product
from one_bypass import test

AB,AZ,ZB=(0,1),(0,3),(1,2)
def suffix(rows,g):
    for choices in product(*rows):
        # A/B spares and a single vacant Z, whatever its orientation.
        stock=[choices.count(0)+1,choices.count(1)+1,sum(x>=2 for x in choices)]
        if stock[g]<2:
            continue
        stock[g]-=2
        for e,row in enumerate((ZB,AZ)):
            if stock[e]//2+(stock[2]//2 if row in rows else 0)>=2:
                return True
    return False

def check():
    cases=0
    for rows in combinations_with_replacement((AB,AZ,ZB),5):
        if len(set(rows))==1:
            continue
        for g in (0,1):
            assert suffix(rows,g)
        z=5-rows.count(AB)
        assert suffix(rows,2)==(z>=2)
        if z==1:
            # Select an AB bypass source. Save the exceptional Z token.
            assert all(test(rows[1:],e) for e in range(3))
        cases+=1
    assert suffix((AB,)*5,0) and suffix((AB,)*5,1)
    assert not suffix((AB,)*5,2)
    print(cases)

if __name__=='__main__':
    assert __debug__
    check()
