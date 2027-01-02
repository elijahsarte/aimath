"""OpenAI Codex. Check the count, receipt and output budgets."""
from itertools import product
from collections import Counter

def check():
    counts=Counter()
    for u,v,a,b,z in product(range(2),range(2),range(3),range(3),range(7)):
        if u+v+a+b+z!=6:continue
        if not z:
            assert u==v==1 and a==b==2
            counts['external']+=1
        elif not u and not v and not a:
            assert 4<=z<=6
            counts['vacant']+=1
    for assignment in product(range(5),repeat=5):
        out=sum((j+1)//2 for j in Counter(assignment).values())
        assert out>=3 and (out+1)//2>=2
        counts['offers']+=1
    for h,j,other in product('WY','BS','HZ'):
        cost,receipts={
          'W':(2,(1+1)//2+1),
          'Y':(4,((3+1)//2)//2+1),
          'Z':(3,2//2+1)
        }[h if other=='H' else 'Z']
        assert 1+cost<=5 and receipts==2
        assert ((5+1)//2+1 if j=='S' else 3+1)==4
        counts['lift']+=1
    assert counts=={'external':1,'vacant':3,'offers':3125,'lift':8}
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
