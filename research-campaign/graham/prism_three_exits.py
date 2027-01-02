"""OpenAI Codex. Independent ordinary alternatives into three active exits."""
from itertools import combinations,product
from collections import Counter

def audit():
    stats=Counter()
    for name,direct in [('plain',((0,),(0,),(1,),(1,),(2,),())),
                        ('mixed',((0,),(0,),(1,),(2,),(1,2),()))]:
        # Z = 3. Each singleton sees two distinct other gateways.
        choices=[list(combinations([i for i in range(4) if i not in d],2))
                 if len(d)==1 else [()] for d in direct[:5]]
        choices.append(list(combinations(range(3),2)))
        for alt in product(*choices):
            directZ=tuple(direct[:5])+((3,),)
            def works(route):
                loads=Counter(route)
                if loads[3]==2:
                    return max(loads[i] for i in range(3))==3
                return sum(loads[i]>=3 for i in range(3))==2
            # Use two horizontal paths. Permit a
            # a direct gateway split if colliding relays can be swapped.
            def split():
                for i,j in combinations(range(6),2):
                    if not alt[i] or not alt[j]:continue
                    for a,b in product(alt[i],alt[j]):
                        if a==b:continue
                        remaining=[d for k,d in enumerate(directZ) if k not in (i,j)]
                        for other in product(*remaining):
                            if not works(other+(a,b)):continue
                            # If i,j's relays for a,b coincide,
                            # j uses that relay to a. For i we
                            # require b among its alternatives, or vice versa.
                            if b in alt[i] or a in alt[j]:return 'split'
                return None
            assert split()
            stats[name]+=1
    return stats

if __name__=='__main__':
    assert __debug__
    counts=audit()
    assert counts=={'plain':729,'mixed':243}
    print(counts)
