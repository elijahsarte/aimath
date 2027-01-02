"""OpenAI Codex. Enumerate spoke separators and final delivery allocations."""
from itertools import product,combinations

def spokes():
    seen=0
    # Three representative sources 0,1,2. Relay labels 3,4,5
    # represent other sites. The opposite gateway j of each
    # transfer is indicated by dest[i].
    for dest in product(*[[j for j in range(3) if j!=i] for i in range(3)]):
        for relay in product(range(6),repeat=3):
            if any(y<3 and y!=dest[i] for i,y in enumerate(relay)):
                continue
            # Reverse path x_j,g_j,y_i,x_i,g_i meets y_j.
            if any(relay[dest[i]] not in (relay[i],i) for i in range(3)):
                continue
            # If y_j is x_i, x_i can go via x_j to g_j.
            if any(y<3 and relay[y]!=i for i,y in enumerate(relay)):
                continue
            assert len(set(relay))==1 and min(relay)>=3
            seen+=1
    return seen

def assign():
    count=0
    # j=-1 means the last exit already has a spare.
    for j,region,cost in product(range(-1,3),range(-1,3),range(3)):
        if cost==0 and region==-1:continue
        # Cost zero indicates no hub. Start with a pair in the region.
        k=next(i for i in range(3) if i not in (j,region))
        stock=[2]*3
        if cost==0:
            stock[region]-=1
        else:
            src=next(i for i in range(3) if i not in (j,k))
            stock[src]-=cost
        if j>=0:stock[j]-=1
        assert min(stock)>=0 and stock[k]==2
        stock[k]-=2
        assert sum(stock)>=(2 if cost==1 else 1)
        count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(spokes(),assign())
