"""OpenAI Codex. Track both layers for the common a,w case."""
from itertools import product

def extra(g,y):
    a=1+(y=='a')
    w=int(y=='w')
    for i in range(5):
        pairs=((a+i)//2,(w+4-i)//2)
        if pairs[g] and sum(pairs)-1+(y=='z')>=2:
            return True
    return False

def bypass(x,ta,tw):
    # Direct x to z through the bypass in each layer; remaining
    # tokens at any source may take either gateway.
    for bt,tt in product(range(2),repeat=2):
        if bt+2*tt>x:
            continue
        for i in range(5-bt-2*tt):
            a=(1+i)//2
            w=(4-bt-2*tt-i)//2
            for va,vw in product(range(a+1),range(w+1)):
                b=bt+a-va+w-vw
                t=tt+(ta+va)//2+(tw+vw)//2+b//2
                if t>=2:
                    return True
    return False

if __name__=='__main__':
    assert __debug__
    cases=[(x,a,w) for x,a,w in product(range(2,5),range(2),range(2))
           if (4+x-1)//x+2-a-w<=3]
    assert all(extra(g,y) for g in (0,1) for y in 'awz')
    assert all(bypass(*case) for case in cases)
    assert not bypass(2,0,0)
    print(6,len(cases))
