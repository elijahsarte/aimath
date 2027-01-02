"""OpenAI Codex. Exhaust relay choices with returns or two external gateways."""
from itertools import product,combinations

def test():
    cases=0
    # A proposal returning to the donor must be able to use the nonemitter.
    # An external proposal offers two gateways, so at least one is a nonemitter.
    for donors in product(range(4),repeat=3):
        if len(set(donors))<2:
            continue
        for f in range(4):
            for s,a in product(range(2),repeat=2):
                t,b=3-s,1-a
                ok=False
                for i,j in combinations(range(3),2):
                    remove=int(donors[i]==f)+int(donors[j]==f)
                    if remove>1:
                        continue
                    assert t>=remove and s+t-remove>=2 and a+b+1==2
                    assert s+2*(2-s)+a+2*b+4<=10
                    ok=True
                assert ok
                cases+=1
    return cases

if __name__=='__main__':
    assert __debug__
    print(test())
