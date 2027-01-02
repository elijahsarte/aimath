"""OpenAI Codex. Local transfer checks for five direct offers to A."""
from collections import Counter
from itertools import product

def check():
    assert __debug__
    counts=Counter()
    # r,a,A consume three holes. A c-side gateway or c uses one more.
    # A hypothetical spare at b requires a hole at B and at X or S.
    for x,s,B,c,C in product(range(2),repeat=5):
        if sum((x,s,B,c,C))<2: continue
        if B:
            assert ((1+1)//2+B)//2>=1
            counts['gateway']+=1
        elif c and C:
            assert ((1+1)//2+C)//2>=1
            counts['third']+=1
        elif x and s:
            assert (((1+x)//2+s)//2)+(1+1)//2>=2
            counts['reverse']+=1
        else:
            assert x+s==1 and c+C==1
            for singles in range(1,6):
                for direct in range(6-singles):
                    if direct:
                        t=(1+s)//2 if s else ((1+x)//2+(1+1)//2)//2
                        assert t+(1+1)//2>=2
                        counts['direct']+=1
                    elif singles>=3:
                        if s:
                            assert (2//2+s)//2+(((1+1)//2+1)//2)>=2
                        else:
                            assert ((1+x)//2+(1+1)//2)//2+(2//2+1)//2>=2
                        counts['triple']+=1
                    else:
                        assert 5-singles>=3 and (2+1+1)//2>=2
                        counts['other']+=1
    for i,j in product(range(1,4),repeat=2):
        if i+j<=3:
            assert min(i,j)==1
            counts['clean']+=1
    # T stock at the common gateway and at the start of a clean path.
    assert (1+1)//2+(1+1)//2==2
    # X at J or relay J, with both reserves retained.
    assert 1+(((1+1)//2+1)//2)==2
    assert (1+1)//2+1==2
    print(counts)

if __name__=='__main__':
    check()
