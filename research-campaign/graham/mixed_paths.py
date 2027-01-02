"""OpenAI Codex. Two types of path choices at zero gap."""
from itertools import combinations,combinations_with_replacement

def test_sdr(n):
    # In the globally colored case encode gateways by a fixed partition.
    checked=0
    for split in range(2,n//2+1):
        opts=[(a,b) for a in combinations(range(split),2)
              for b in combinations(range(split,n),2)]
        for rows in combinations_with_replacement(opts,4):
            # Record every reachable subset after adding one row.
            possible={0}
            for a,b in rows:
                possible={m|1<<v for m in possible for v in a+b if not m>>v&1}
            assert any((m&((1<<split)-1)).bit_count()==2 for m in possible)
            checked+=1
    return checked

def counts():
    cases=0
    for h in (3,4,5):
        for b in range(h):
            H=h-1-b
            for j in range(b+1):
                F=h+1-j
                cases+=1
                if b<2:
                    assert min(3-b,2*(2-b))*F>H
                elif h==3:
                    assert b==2 and H==0
                elif h==4:
                    assert H<=1 and F>=2 and 2+2>b
                else:
                    live=min(3-H,(4-H+1)//2)
                    assert live*F>2*(b-j)
    return cases

if __name__=='__main__':
    print(counts(),[test_sdr(n) for n in range(4,9)])
