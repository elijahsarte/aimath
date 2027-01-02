"""OpenAI Codex. Two-route incidence and independent simultaneous receipts."""
from itertools import product,combinations
from seven_holes import audit

def collisions():
    # At most three holes. Good repeated columns require a vacant gateway
    # on every offer. Charge per row as a multi-exit gateway can recur.
    count=0
    for k in range(4):
        for bad in range(-1,k+1):
            # k is a possible occupied bad exit with an empty gateway.
            rows=list(combinations(range(k+(bad==k)),2))
            for matrix in product(rows,repeat=3):
                count+=1
                if bad==k and sum(k in row for row in matrix)>1:
                    continue
                repeated={j for j in range(k) if j!=bad and
                          sum(j in row for row in matrix)>1}
                if any(k+len(repeated.intersection(row))+(k in row)>3
                       for row in matrix):
                    continue
                assert k==2 and bad in (0,1) and len(repeated)==1
    return count

def schedules():
    # Two local tokens each see both columns via distinct intermediates.
    # A common intermediate can use either token's outgoing edge.
    count=0
    for a,b in product(range(4),repeat=2):
        if a==b:
            continue
        arcs={(0,0),(1,1),(a,0),(b,1)}
        assert any(x!=y and (x,j) in arcs and (y,1-j) in arcs
                   for x,y,j in product((0,1),(a,b),(0,1)))
        count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(audit(),collisions(),schedules())
