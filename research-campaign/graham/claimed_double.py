"""OpenAI Codex. Check spare availability in the claimed-exit argument."""
from itertools import combinations

def run():
    sites=set('rzexvabyijkl')
    cases=0
    for hs in combinations(sorted(sites-{'r','z','x'}),2):
        h=set(hs)|set('rzx')
        if not (h&set('ve')):
            continue
        u,=(h-set('rzx')-{min(h&set('ve'))})
        Z=set('abez')|{u}
        # y may be another vacant source, i a root neighbor, j a z predecessor.
        for g in 'ab':
            for p in 'ikl':
                if len(Z&{g,p})<=1:
                    assert p not in h
                    cases+=1
        for p in 'abjkl':
            if len(Z&{p,'z'})<=1:
                assert p not in h and p not in 'ab'
                cases+=1
    print(cases)

if __name__=='__main__':
    assert __debug__
    run()
