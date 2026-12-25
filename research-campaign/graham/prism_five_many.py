"""OpenAI Codex. Two-sink rerouting, cut replays and stock checks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from prism_shared_mix import transfer, follow, move


def paths(arcs,start):
    out = set()

    def extend(v,mask):
        for w in arcs[v]:
            if w>=3:
                out.add((mask,w-3))
            elif start!=w and not mask>>w&1:
                extend(w,mask|1<<w)
    extend(start,0)
    return tuple(sorted(out))


def exchange(counts):
    # Sinks 3,4 correspond to Z and one class. The sources are
    # 0,1,2, whose transit spares can be used even with injections.
    labels = [(i,j) for i in range(3) for j in range(5) if i!=j]
    assert len(labels)==12
    for graph in range(1<<len(labels)):
        arcs = [[] for _ in range(3)]
        for i,(u,v) in enumerate(labels):
            if graph>>i&1:
                arcs[u].append(v)
        choices = [paths(arcs,i) for i in range(3)]
        for row in combinations_with_replacement(range(3),6):
            possible = {(0,0)}
            for i in row:
                possible = {(m|u,a+b) for m,a in possible for u,b in choices[i]
                            if not m&u}
            counts['networks'] += 1
            arrivals = {n for m,n in possible}
            if not arrivals.intersection({0,1}):
                continue
            two = any(not m&n for i,j in combinations(row,2)
                      for m,a in choices[i] if a for n,b in choices[j] if b)
            if two:
                assert 2 in arrivals
                counts['reroute'] += 1
            else:
                cuts = [1<<i for i in range(3)
                        if all(m>>i&1 for j in row for m,a in choices[j] if a)]
                if not cuts:
                    assert sum(any(a for m,a in choices[j]) for j in row)<=1
                counts['unit cut'] += 1


def replay(counts):
    for pair in combinations(range(6),2):
        for cut in [None,*range(6)]:
            left = set(range(6))-set(pair)-{cut}
            assert len(left)>=3
            counts['reserve'] += 1
    for d in range(4,7):
        for holes in (2,3):
            for distribution in combinations_with_replacement(range(holes+1),d):
                repeated = any(distribution.count(j)>1 for j in range(holes))
                if holes==3:
                    assert repeated or holes in distribution
                elif not repeated and d>=5:
                    assert distribution.count(holes)>=3
                counts['hole counts'] += 1


def alternatives(counts):
    # A packed route has relay and last gateway. Z=0, all other
    # gateways reach one or both first-class exits.
    for r,s in product(permutations(range(4),2), repeat=2):
        for p,q in product(permutations(range(5),2), repeat=2):
            paths = {(relay,gate) for a,b in ((r,p),(s,q)) for relay,gate in zip(a,b)}
            choices = [[(u,v) for u,v in paths if u in row] for row in (r,s)]
            assert any(x!=y and a!=b and (0 not in p+q or a*b==0)
                       for (x,a),(y,b) in product(*choices))
            counts['live routes'] += 1


def duplicate(counts):
    for u in 'ab':
        for via in ('xA','x'):
            # Live routes L-H-A and M-R-Z, with distinct relay spares.
            D = Counter('x'*8+'LLMMHAR')
            T = Counter(x=1)
            transfer(D,T,'x')
            if 'A' in via:
                follow(D,'LHA')
                transfer(D,T,'A')
            follow(T,via+u)
            follow(D,'MRZ')
            for _ in range(3):
                move(D,'x','Z')
            for _ in range(2):
                move(D,'Z',u)
            transfer(D,T,u)
            move(T,u,'r')
            assert T['r']==1
            counts['live duplication'] += 1
        for contact in 'xHIZ':
            D = Counter('x'*10+'LLHIV')
            T = Counter(x=1,H=1)
            transfer(D,T,'x')
            if contact=='Z':
                follow(D,'LVZ')
                follow(D,'xHI')
            else:
                if contact=='x':
                    D['x']+=1
                follow(D,'LV'+'xHI'['xHI'.index(contact):])
            transfer(D,T,'I')
            follow(T,'xHI'+u)
            for _ in range(3+int(contact!='Z')):
                move(D,'x','Z')
            for _ in range(2):
                move(D,'Z',u)
            transfer(D,T,u)
            move(T,u,'r')
            assert T['r']==1
            counts['last live donor'] += 1


if __name__=='__main__':
    assert __debug__
    stats=Counter()
    replay(stats)
    alternatives(stats)
    duplicate(stats)
    exchange(stats)
    assert stats['networks']==114688
    print(stats)
