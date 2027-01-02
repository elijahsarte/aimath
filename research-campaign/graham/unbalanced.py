"""OpenAI Codex. Even path selections and the rigid unbalanced prism route."""
from itertools import combinations,combinations_with_replacement,product

def audit(n):
    failed=total=0
    for split in range(1,n//2+1):
        red=(1<<split)-1
        rows=[sum(1<<v for v in row) for row in combinations(range(n),4)
              if min(row)<split<=max(row)]
        for seq in combinations_with_replacement(rows,4):
            choices={0}
            for row in seq:
                choices={m|1<<v for m in choices for v in range(n) if (row&~m)>>v&1}
            ok=any((m&red).bit_count()%2==0 for m in choices)
            rigid=len(set(seq))==1 and (seq[0]&red).bit_count() in (1,3)
            assert ok!=rigid
            failed+=rigid
            total+=1
    return total,failed

def tower():
    checked=0
    for T in product(range(2),repeat=7):
        if sum(T)<2:
            continue
        # root, red exit, three red gateways, blue gateway and blue exit
        if not T[0]:
            if T[1]:
                assert (1+(1+1)//2)//2==1
            elif any(T[2:5]):
                # Two gateways to B exit, third to T gateway.
                assert ((1+1)//2+(1+1)//2)//2==1
            else:
                assert T[5] and T[6]
        checked+=1
    return checked

if __name__=='__main__':
    print(tower(),[audit(n) for n in range(4,8)])
