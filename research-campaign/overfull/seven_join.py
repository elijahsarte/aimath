"""OpenAI Codex. Exhaust the two-cut palette gluing and shore budgets."""
from itertools import product,permutations

def check():
    assert __debug__
    palettes=range(1,32)
    pairs={(x,y):next(((i,j) for i in range(5) for j in range(5)
                      if i!=j and (x>>i)&1 and (y>>j)&1),None)
           for x,y in product(palettes,repeat=2)}
    left={k:v for k,v in pairs.items() if not k[0]&k[1] or
          (k[0]==k[1] and k[0].bit_count()>=2)}
    right={k:v for k,v in pairs.items() if min(x.bit_count() for x in k)>=2}
    assert None not in left.values() and None not in right.values()
    maps={(a,b):p for p in permutations(range(5)) for a in permutations(range(5),2)
          for b in [(p[a[0]],p[a[1]])]}
    assert len(maps)==400
    for a,b in product(left.values(),right.values()):
        p=maps[b,a]
        assert (p[b[0]],p[b[1]])==a
    for c in range(3):
        ds=(3-c,3+c)
        assert tuple((35-d-c)//2 for d in ds)==(16,16-c)
    print(len(left),len(right),len(left)*len(right))

if __name__=='__main__':
    check()
