"""OpenAI Codex. Parent, donor and matched reserve incidence audit."""
from itertools import product

def audit():
    # 0 donor, 1 parent, 2..4 other active donors.
    count=tight=0
    for s in (0,1):
        for parent_to_emitter in (False,True):
            for parent_dest in ([0] if parent_to_emitter else [1,2]):
                baseline=[3,1,1]
                baseline[parent_dest]-=1
                assert baseline[0]>=s+1
                for p in product((-1,3,4),repeat=5):
                    matched=[v for v in p if v>=0]
                    if len(matched)!=len(set(matched)):
                        continue
                    # Single gateways 0..2, vacant multiple 3,4, occupied multiple 5.
                    choices=[]
                    for x,k in enumerate(p):
                        if k>=0:
                            continue
                        for g in (0,1,2,*matched,5):
                            if (x,g)==(0,0):
                                continue
                            used={x}
                            if g in matched:
                                used.add(p.index(g))
                            for extra in (False,True):
                                if extra and 1 in used:
                                    continue
                                stock=baseline+[0,0,1]
                                stock[0]-=int(0 in used)
                                stock[parent_dest]+=int(extra)
                                stock[g]+=len(used)
                                if sum(t//2 for t in stock)>=2:
                                    break
                            else:
                                choices.append((x,g))
                    assert len(choices)<=2
                    count+=1
                    tight+=len(choices)==2
    return count,tight

if __name__=='__main__':
    assert __debug__
    print(audit())
