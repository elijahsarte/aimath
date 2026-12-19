"""OpenAI Codex. Independent choices when Z can end at a or b."""
from collections import Counter
from itertools import combinations,product

def solve(direct,alt):
    for i,j in combinations(range(6),2):
        for a,b in product(alt[i],alt[j]):
            if a==b or (b not in alt[i] and a not in alt[j]):continue
            for rest in product(*(d for k,d in enumerate(direct) if k not in (i,j))):
                load=Counter((a,b)+rest)
                if sum(load[x]>=3 for x in range(3))==2:return 'ordinary'
                if load[3]==2 and max(load[x] for x in range(3))==3 and 1 in (load[0],load[1]):
                    return 'via Z'
    return None

def checks():
    stats=Counter()
    for kind in ('plain','mixed'):
        for i in (0,2):
            a,b,c=i,(i+1)%3,(i+2)%3
            direct=([(a,),(b,),(b,),(c,),(c,)] if kind=='plain' else
                    [(a,),(a,),(b,),(c,),(b,c)])+[(3,)]
            choices=[]
            for d in direct:
                if d==(3,): choices.append([(0,2),(1,2)])
                elif len(d)==2: choices.append([()])
                else:
                    choices.append([p for p in combinations(set(range(4))-set(d),2)
                                    if 2 in d or 2 in p])
            for alt in product(*choices):
                result=solve(direct,alt)
                assert result,(direct,alt)
                stats[kind,result]+=1
    return stats

if __name__=='__main__':
    assert __debug__
    stats=checks()
    assert stats=={('plain','ordinary'):50,('plain','via Z'):190,
                   ('mixed','ordinary'):4,('mixed','via Z'):116}
    print(stats)
