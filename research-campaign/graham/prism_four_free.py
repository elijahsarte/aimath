"""OpenAI Codex. Check the unpaid broad singleton profile and a strict example."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

def profiles():
    stats=Counter()
    # Three two-or-more-element offers. Every distinguishing witness to
    # a third site uses at most two chosen representatives per row.
    for rows in combinations_with_replacement(list(combinations(range(6),2)),3):
        if len(set().union(*rows))>=3:
            assert any(len(set(v))==3 for v in product(*rows))
            stats['Hall']+=1
        else:
            assert rows[0]==rows[1]==rows[2]
            stats['common']+=1
    # Given just A,B the three donor sites have between one and three
    # distinct positions. P and Z are disjoint from all these sites.
    for m in (1,2,3):
        for holes in combinations(range(7+m),3):
            if 0 not in holes and 1 not in holes:continue
            sources=set(range(4,4+m))
            if sources-set(holes) and not {2,3}<=set(holes):continue
            x=next(iter(sources.intersection(holes)),4)
            assert len(set(holes)-{0,1,2,3,x})<=1
            stats['bypass']+=1
    # Four holes, two empty exits. No single gateway remains.
    for rows in combinations_with_replacement(range(1,4),4):
        # 1 or 2 stands for an isolated claim to its exit, 3 for AB.
        if any(x!=3 and any(i!=j and y&x for j,y in enumerate(rows))
               for i,x in enumerate(rows)):continue
        assert rows==(3,3,3,3)
        stats['two exits']+=1
    for k,p in ((4,1),(5,2)):
        assert (k-1)==p+2 and k-max(p,2)>=2
        for i,j in ((p,4),(p+2,2)):
            for a,b in ((0,1),(1,0)):
                assert i>=a and j>=b and i-a+j-b<=k
                stats['suffix']+=1
    # One empty exit, four holes. Each surviving row has at least two
    # gateways, or one near claim. Bit 0 means Y, others distinguish
    # occupied offers. A conflict only needs two occupied offers.
    masks=[i for i in range(1,8) if i.bit_count()>=2]
    for rows in combinations_with_replacement(masks+[8],4):
        if 8 in rows:continue # every other row has a live or near claim
        if any(x&2 and y&4 for x,y in permutations(rows,2)):continue
        assert rows in ((3,)*4,(5,)*4)
        stats['one exit']+=1
    # One empty exit, five holes. The two remaining nonexit holes
    # are either a-only gateways, gateways reaching an occupied exit,
    # or far. At least three nonlive rows besides P must fit.
    for types in product('aof',repeat=2):
        rows=[i for i in range(1,4) if all(not i>>j&1 or t!='f'
              for j,t in enumerate(types)) and (i==3 or types[i-1]=='o')]
        for stock in combinations_with_replacement(rows,3):
            if any(t=='o' and sum(i>>j&1 for i in stock)>1
                   for j,t in enumerate(types)):continue
            assert types==('a','a') and stock==(3,3,3)
            stats['two vacant']+=1
    return stats

def example():
    # Root 0, cliques E,G,V,S, then x. G's special gateway is 7.
    groups=[list(range(1+6*i,7+6*i)) for i in range(4)]
    edges=set()
    def add(i,j):
        assert i!=j
        edges.add(tuple(sorted((i,j))))
    for g in groups:
        for i,j in combinations(g,2):add(i,j)
    for g,h in zip(groups,groups[1:]):
        for i,j in product(g,h):add(i,j)
    for i in groups[0]:add(0,i)
    for i in groups[3]:
        add(7,i)
        add(25,i)
    add(7,25)
    adj=[0]*26
    for i,j in edges:
        adj[i]|=1<<j
        adj[j]|=1<<i
    full=(1<<26)-1
    assert adj[7]==full-1-(1<<7)
    def reach(mask,source):
        seen=front=1<<source
        d=0
        while front:
            s=0
            while front:
                b=front&-front
                front-=b
                s|=adj[b.bit_length()-1]
            front=s&mask&~seen
            if not front:break
            d+=1
            seen|=front
        return seen,d
    assert reach(full,0)==(full,3)
    assert reach(full-(1<<7),0)==(full-(1<<7),5)
    assert reach(full-(1<<7)-(1<<25),0)[1]==4
    count=0
    for removed in combinations(range(26),5):
        mask=full-sum(1<<i for i in removed)
        assert reach(mask,(mask&-mask).bit_length()-1)[0]==mask
        count+=1
    for root in range(5):assert 4-root+root//2>=2
    return len(edges),count

if __name__=='__main__':
    assert __debug__
    print(profiles(),example())
