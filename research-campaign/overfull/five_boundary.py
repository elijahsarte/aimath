"""OpenAI Codex. Compatibility of one repeated color across quintic cuts."""
from seven_ports import graphs,combinations,product,Counter,permutations
from repeat_test import paint

pairs=list(combinations(range(5),2))

def signatures():
    result={}
    counts=Counter()
    for g in graphs():
        if not 8<=len(g)<=14:continue
        deg=[sum(v in e for e in g) for v in range(7)]
        if max(deg)>5:continue
        dense=[s for n in (2,4,6) for s in combinations(range(7),n)
               if sum(i in s and j in s for i,j in g)>5*n//2-5]
        for p in product(*(range(max(0,3-x),6-x) for x in deg)):
            if sum(p)!=5:continue
            ports=[i for i,m in enumerate(p) for _ in range(m)]
            bad=any(sum(p[v] for v in s)+sum(i in s and j in s for i,j in g)>5*len(s)//2 for s in dense)
            collision=sum(1<<k for k,(a,b) in enumerate(pairs) if ports[a]==ports[b])
            repeat=sum(1<<k for k,(a,b) in enumerate(pairs)
                       if ports[a]!=ports[b] and paint(g,ports,a,b))
            def mask(s):return sum(1<<i for i,v in enumerate(ports) if v in s)
            violated=tuple(sorted({mask(s) for s in dense if sum(p[v] for v in s)+sum(i in s and j in s for i,j in g)>5*len(s)//2}))
            tight=tuple(sorted({mask(s) for n in (1,5) for s in combinations(range(7),n)
                                if sum(i in s and j in s for i,j in g)==5*(n//2)}))
            triple=0
            for k,pair in enumerate(pairs):
                indices=[a for a in range(5) if a not in pair]
                if len({ports[a] for a in indices})==3 and paint(g,ports,*indices):triple|=1<<k
            sig=(len(g),bad,collision,repeat,violated,tight,triple)
            result.setdefault(sig,(g,p))
            counts[len(g),bad]+=1
    print(counts,len(result),flush=True)
    assert counts=={(j,b):v for j,row in enumerate(((30,0),(841,5),(3855,37),(6933,63),(5965,47),(2429,14),(375,72)),8) for b,v in enumerate(row) if v}
    assert len(result)==270
    return result

def check():
    table=signatures()
    maps=[[pairs.index(tuple(sorted((perm[a],perm[b])))) for a,b in pairs]
          for perm in permutations(range(5))]
    def move(mask,f):
        return sum(1<<f[i] for i in range(10) if mask>>i&1)
    fails=set()
    for s in table:
        if not s[1]:continue
        for t in table:
            if s[3].bit_count()+t[3].bit_count()>10:continue
            for perm,f in zip(permutations(range(5)),maps):
                if s[2]&move(t[2],f) or s[3]&move(t[3],f) or s[6]&move(t[6],f):continue
                def translate(m):return sum(1<<perm[i] for i in range(5) if m>>i&1)
                if any(not a&~translate(b) for a in s[4] for b in t[5]):continue
                if any(not translate(a)&~b for a in t[4] for b in s[5]):continue
                if not fails:print('first',s,t,table[s],table[t],f,flush=True)
                fails.add((s,t))
                break
    print('fails',len(fails))
    assert not fails

if __name__=='__main__':
    assert __debug__
    check()
