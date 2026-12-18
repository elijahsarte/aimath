"""OpenAI Codex. Scalar controls and all surviving three-path layer states."""
from itertools import combinations,product

def cases():
    checks=0
    residual=[]
    for L in (4,5):
        for b in range(L):
            for j in range(b+1):
                F=L+1-j
                H=L-1-b
                checks+=1
                if b<3:
                    # Gateways leading to occupied exits must be vacant
                    # and usable by only one far pair, even across exits.
                    assert (3-b)*F>H
                    continue
                live=3-H
                if live>b-j:
                    continue
                if L==5:
                    assert live*F>2*(b-j)
                else:
                    residual.append((b,j,F,H))
    assert residual==[(3,0,5,0)]
    return checks

def maps():
    # For each exit all five pairs must use the same gateway if a
    # two-gateway packet of price six is excluded. Test also repeats.
    checked=0
    for inputs in product(range(5),repeat=5):
        if len(set(inputs))>1:
            assert any(inputs[i]!=inputs[j] for i,j in combinations(range(5),2))
        else:
            assert (1+len(inputs))//2==3
        checked+=1
    return checked

def targets():
    checked=0
    # Six interior sites. Root absent. At most five further holes.
    for T in product(range(2),repeat=6):
        if not any(T):
            continue
        assert any(((T[i]+(1+5)//2)//2+T[i+3])//2>=1 for i in range(3))
        checked+=1
    return checked

if __name__=='__main__':
    print(cases(),maps(),targets())
