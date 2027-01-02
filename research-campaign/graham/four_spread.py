"""OpenAI Codex. Two distinct source sites and two reverse relay paths."""
from five_three import partitions
from itertools import product
from collections import Counter

def check():
    c=Counter()
    for p in partitions(n=2):
        # relay positions 0,1 belong to u and positions 2,3 to v
        assert any(i!=j and ((i in p[::2] and j in p[1::2]) or
                            (i in p[1::2] and j in p[::2]))
                   for i in p[:2] for j in p[2:])
        c['pairs']+=1
    for z in (0,1):
        for x,y,w,live in product(range(5),repeat=4):
            if x+y+w+live!=4 or not x>=y>=w or (w and not z):continue
            if live>=2-z or (z and x>=2):continue
            if x==4:continue
            assert not z and not w
            if not y:
                assert x==3 and live==1
                c['one occupied source']+=1
            else:
                c['two holes used']+=1
    for a,b in product(range(3),repeat=2):
        # 0 sees Z, 1 sees other gateway, 2 offers horizontally
        if a==b==0:
            assert 4//2==2
        else:
            other=a or b
            assert (4+int(other==2)+1)//2+int(other==1)>=3
        c['live choices']+=1
    assert c=={'pairs':7,'live choices':9,'two holes used':3,'one occupied source':1}
    print(c)

if __name__=='__main__':
    assert __debug__
    check()
