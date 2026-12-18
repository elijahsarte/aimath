"""OpenAI Codex. All labeled pairs of exit lists after fixing two own exits."""
from itertools import product

def check():
    rows=[]
    for degree in range(6,11):
        masks=[m for m in range(1<<(degree-2)) if m.bit_count()>=4]
        pairs=[(a,b) for a,b in product(masks,repeat=2) if not a&b]
        assert len(pairs)==(70 if degree==10 else 0)
        assert all(a+b==(1<<(degree-2))-1 for a,b in pairs)
        rows.append((degree,len(masks)**2,len(pairs)))
    return rows

if __name__=='__main__':
    assert __debug__
    print(check())
