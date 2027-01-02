"""OpenAI Codex. Exact disjoint-resource price checks for a six-site clique."""
from itertools import combinations, combinations_with_replacement

def bits(mask):
    while mask:
        b=mask & -mask
        yield b
        mask-=b

def price(rows,spare,exits):
    # A mask identifies consumed pairs above bit 5 and consumed singles below.
    options=set()
    for i,row in enumerate(rows):
        x=64<<i
        if row & exits:
            options.add((x,2))
        for b in bits(row & spare):
            options.add((x+b,3))
        for j in range(i):
            if rows[j]&row:
                options.add((x+(64<<j),4))
    if spare & exits:
        # Direct solve if an option uses the occupied exit as its own center.
        return min([3 if any(r&exits&spare for r in rows) else 99]+
            [c+1 for m,c in options if spare&exits&~m])
    return min((c+d for m,c in options for v,d in options if not m&v),default=99)

def check(pairs):
    triples=[sum(x) for x in combinations(bits(63),3)]
    count=0
    worst=[0,0]
    for rows in combinations_with_replacement(triples,pairs):
        # Permute within exits and within their complement to normalize spares.
        for i in range(4):
            for j in range(4):
                inactive=6-i-j
                base=inactive+1<=2*pairs
                test=inactive+1<=pairs-1 and pairs>=4
                if not (base or test):
                    continue
                spare=(1<<i)-1+8*((1<<j)-1)
                c=price(rows,spare,7)
                if base:
                    assert c<=8
                    worst[0]=max(worst[0],c)
                if test:
                    assert c<=pairs+1
                    worst[1]=max(worst[1],c)
                count+=1
    return count,worst

if __name__=='__main__':
    for p in range(2,6):
        print(p,check(p),flush=True)
