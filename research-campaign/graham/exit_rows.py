"""OpenAI Codex. Exhaust the hole and near-pair counts in the exit-row proof."""
from collections import Counter

def certify(L,g,d,b,near):
    h=L-g
    assert 1<=h and 0<=b<=min(d,h-1) and d>=1+(g==0)
    assert 0<=near<=b  # distinct empty exits, otherwise a cheap solve
    far=L+1-near
    blank=h-1-b
    width=max(1,2-g,6-g-d)
    live=width-blank
    assert far>blank
    if L==1:
        assert near==0 and live>=2 and d>=2
        return 'two paths'
    if b<d:
        assert (live>=1 and L+2>=4) or L+2>=5
        return 'exit spare'
    assert L>=3 and live>=7-L
    if near:
        assert live>=1 or L+2>=6
        return 'pair and packet'
    if L==3:
        assert live>=4
        return 'four paths'
    if L<=5:
        assert live>=2
        return 'two spares'
    assert far-2>blank and far-1>blank+1 and L+2>=8
    return 'two packets'

if __name__=='__main__':
    counts=Counter(certify(L,g,d,b,near)
        for L in range(1,33) for g in range(L)
        for d in range(1+(g==0),34)
        for b in range(min(d,L-g-1)+1) for near in range(b+1))
    print(sum(counts.values()),counts)
