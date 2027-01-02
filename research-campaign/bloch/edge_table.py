"""OpenAI Codex. Compact, independently replayable edge credit table."""
from hashlib import sha256
from pathlib import Path
from corner_disks import W, enlarged, center, tests
from edge_credit import Q, key, edges

PATH=Path(__file__).with_name('edge_prices.txt')
SCALE=10**24

def index():
    pairs=set()
    for p,q,w,u,l in edges():
        for j in range(3):
            for sign in (-1,1):
                def image(v):
                    return key(tuple((j+sign*t)%3 for t in v))[0]
                pairs.add(tuple(sorted((image(w),image(u)))))
    return sorted(pairs)

def digest(pairs):
    return sha256(repr(sorted(pairs)).encode()).hexdigest()

def read():
    lines=PATH.read_text(encoding='ascii').splitlines()
    pairs=index()
    assert lines[0]==digest(pairs) and len(lines)==len(pairs)+1
    raw=list(map(int,lines[1:]))
    assert min(raw)>=0
    return {p:Q(v,SCALE) for p,v in zip(pairs,raw)}

def certify(_,pairs):
    assert sorted(pairs)==index()
    lines=[digest(pairs)]+[str(int(SCALE*pairs[p])) for p in sorted(pairs)]
    result='\n'.join(lines)+'\n'
    if PATH.exists():
        assert PATH.read_text(encoding='ascii')==result
    else:
        with PATH.open('x',encoding='ascii') as out:out.write(result)
    table=read()
    assert all(0<=pairs[p]-v<Q(1,SCALE) for p,v in table.items())
    return len(table)

if __name__=='__main__':
    assert __debug__
    print(tests(W,rescale=True,translated=enlarged,midpoint=center,selector=certify))
