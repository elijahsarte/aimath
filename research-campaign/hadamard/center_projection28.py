"""OpenAI Codex. Separate the two degree-four centers after the walk bounds."""
from leaf_projection28 import live, leaves, defaultdict, Counter, sandwich
from itertools import combinations,product


def choices(K,g):
    assert K[2][:2]==(2,4)
    centers=[row for i,row,f in g if i==2]
    demands=Counter(centers[0])
    assert demands[2]==centers[1].count(2)<=1
    groups=defaultdict(list)
    for j,(i,row,f) in enumerate(g):
        if i==2:continue
        assert row.count(2)<=2
        if row.count(2)==2:demands[i]-=1
        if row.count(2)==1:groups[i].append(j)
    assert all(d>=0 for d in demands.values())
    for picked in product(*(combinations(js,demands[i]) for i,js in groups.items())):
        first={j for a in picked for j in a}
        if any(j and g[j-1]==g[j] and j-1 not in first for j in first):continue
        new=[]
        seen=0
        for j,(i,row,f) in enumerate(g):
            row2=[t for t in row if t!=2]
            if i==2:
                idx=5 if seen else 2
                if 2 in row:row2.append(7-idx)
                seen+=1
            else:
                idx=i
                if row.count(2)==2:row2.extend((2,5))
                elif 2 in row:row2.append(2 if j in first else 5)
            new.append((idx,tuple(sorted(row2)),f))
        assert Counter((i,j) for i,row,f in new for j in row)==Counter((j,i) for i,row,f in new for j in row)
        ext=K+((1,*K[2][1:]),)
        yield leaves(ext,new)


def stars(counts):
    for idx,K,g,delta in live(defaultdict(Counter)):
        for ext,new in choices(K,g):
            counts['input']+=1
            if sandwich(ext,new,delta,counts):
                counts['survive']+=1
                yield idx,ext,new,delta


if __name__=='__main__':
    c=Counter()
    out=Counter(idx for idx,*_ in stars(c))
    print(c,len(out))
