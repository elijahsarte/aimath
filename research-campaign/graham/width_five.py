"""OpenAI Codex. Exact tests of the width-five small-hole alternatives."""
from itertools import combinations,combinations_with_replacement,product

def four_rows(n):
    # Occupied gateways with at least one exit of each color per row.
    count=0
    for split in range(1,n):
        options=[s for k in range(3,n+1) for s in combinations(range(n),k)
                 if min(s)<split<=max(s)]
        for rows in combinations_with_replacement(options,4):
            count+=1
            if len(set().union(*rows))<4:
                assert len(set(rows))==1 and len(rows[0])==3
                continue
            a=next(x for x in product(*rows) if len(set(x))==4)
            if sum(i<split for i in a)%2:
                major=sum(i<split for i in a)==3
                triple=[v for v in a if (v<split)==major]
                assert len(set(triple))==3
                for y in triple:
                    assert len(set(triple)-{y})==2
    return count

def packet(rows,n):
    # At h=4, b=2 and H=1. Zero is the only empty gateway.
    # Each row offers two exits and at least three gateway sites.
    live=[(a-{0},b-{0}) for a,b in rows]
    for i,j in combinations(range(len(rows)),2):
        for e in range(2):
            if any(u!=v for u in live[i][e] for v in live[j][e]):
                return True
    return False

def five_rows():
    # Globally fixed gateway-to-exit incidence. Normalize the two
    # occupied choices per row by examining all three-element rows.
    sites=set(range(4))
    count=bad=0
    for types in product((1,2,3),repeat=4):
        options=[]
        for row in combinations(sites,3):
            a,b=({i for i in row if types[i]&e} for e in (1,2))
            if a and b:
                options.append((a,b))
        for rows in combinations_with_replacement(options,5):
            count+=1
            if not packet(rows,4):
                bad+=1
                assert len({frozenset(a|b) for a,b in rows})==1
                a,b=rows[0]
                assert len(a-{0})==len(b-{0})==1 and 0 in a|b
    return count,bad

def vertical():
    # Four at the vacant B gateway plus a transferred pair via T.
    assert 4//2+1+1==4
    # A common occupied gateway with five incoming pairs sends three.
    assert (1+5)//2==3
    # Four pairs shared between two occupied red gateways.
    assert ((1+1)//2+1)//2+0==1
    assert (3+1)//2==2

if __name__=='__main__':
    vertical()
    print([four_rows(i) for i in (3,4,5)],five_rows())
