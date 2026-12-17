"""OpenAI Codex. Quotient residual assignments by exceptional symmetries."""
from itertools import permutations,product
from fixed30 import assignments,checkrow,blocks,Counter,groups,size

def candidates(kinds,row):
    start=kinds.index(max(kinds))
    equiv={}
    for i in range(start):
        equiv.setdefault((kinds[i],tuple(sorted(row[i]))),[]).append(i)
    images=[]
    for picks in product(*(permutations(c) for c in equiv.values())):
        p=list(range(start))
        for c,a in zip(equiv.values(),picks):
            for i,j in zip(c,a):p[i]=j
        assert sorted(p)==list(range(start))
        images.append(p)
    for f in assignments(kinds,row):
        d=checkrow(kinds,row,f)
        inner=[(i,j)for i in range(start) for j in f[i] if i<j<start]
        # All bulk vertices have original degree three and the same label.
        assert all(k==max(kinds)and len(v)==3 for k,v in zip(kinds[start:],row[start:]))
        def code(p):
            return (tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in inner)),
                    tuple(sorted(sum(1<<p[i] for i in adj) for adj in f[start:])))
        yield f,d,min(map(code,images))

def test():
    total=Counter()
    for idx,r,kinds,row in blocks():
        seen={}
        for f,d,key in candidates(kinds,row):
            count=size(groups(f,d)[0])
            total[idx,'before']+=count
            total[idx,'seen']+=1
            if key in seen:
                assert seen[key]==count
                continue
            seen[key]=count
            total[idx,'after']+=count
            total[idx,'kept']+=1
    assert sum(v for (i,k),v in total.items()if k=='before')==196215959055
    print(total)
    print(sum(v for (i,k),v in total.items()if k=='after'))
    print(sum(v for (i,k),v in total.items()if k=='kept'))

if __name__=='__main__': test()
