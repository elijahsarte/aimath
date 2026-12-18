"""OpenAI Codex. Exact coverage audit for the two distance layers."""
from itertools import product

def check():
    rows=0
    for m in range(1,4):
        n=3
        for assignments in product(range(m+1),repeat=2*n):
            reserved=[[] for _ in range(m+1)]
            for i,y in enumerate(assignments):
                reserved[y].append(i)
            if any(len(s)>2 for s in reserved[1:]):
                continue
            blocked={s[0]//2 for s in reserved[1:] if len(s)==1}
            survivors={i//2 for i in reserved[0]}-blocked
            paid=sum(bool(s) for s in reserved[1:])
            assert n<=len(survivors)+paid
            for target in survivors:
                for y in range(1,m+1):
                    if reserved[y]:
                        assert any(i//2!=target for i in reserved[y])
            rows+=1
    paths=0
    for v,w in product(range(3),repeat=2):
        # 0 spare, 1 direct reserve, 2 two-step reserve.
        H=int(v!=0)+int(w!=0)
        E=max(2+int(v==2)+int(w==2),2+H)
        h=9+E+H
        assert 3+(1+v)+(1+w)+2+6<=h+2
        paths+=1
    return rows,paths

if __name__=='__main__':
    assert __debug__
    print(check())
