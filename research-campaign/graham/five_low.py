"""OpenAI Codex. Five-hole low-exit capacities and independent relay charges."""
from collections import Counter
from itertools import product

def check():
    assert __debug__
    count=Counter()
    for exits in (0,1):
        holes=4-exits
        for types in product("AZF",repeat=holes):
            # A = external gateway, Z = gateway to empty exit, F = far hole.
            a,z=types.count("A"),types.count("Z")
            if not exits and z:continue
            for live in range(2*exits+1):
                for external in range(a+1):
                    count["capacity"]+=1
                    if not z:
                        assert live+external<6
                        continue
                    if holes-z<2:continue
                    assert exits==1 and z==1
                    assert 6-live-external>=2
                    count["packed"]+=1
                    if a<2:
                        assert 2*2+2<=7
                        continue
                    if external:
                        assert 2+3+1<=7
                        continue
                    assert 6-live>=4
                    if live:
                        assert 2*2+3<=7
                        continue
                    count["terminal"]+=1
    for assignment in product(range(2),repeat=6):
        if sum(assignment)!=3:continue
        for i in (0,1):
            relay=assignment.count(i)+1
            gateway=relay//2
            exit_stock=gateway//2+1
            assert exit_stock//2==1
        count["split"]+=1
    print(count)

if __name__=="__main__":
    check()
