"""OpenAI Codex. Exhaust the five-edge cut patterns and check sharpness."""
from itertools import combinations,combinations_with_replacement,permutations
from collections import Counter
from price_cut import capacity,solve

pairs=list(combinations(range(5),2))

def mask(v,internal):
    return sum(1<<k for k,(i,j) in enumerate(pairs)
               if v[i]==v[j] or tuple(sorted((v[i],v[j]))) in internal)

def sides():
    for m in range(2,6):
        p=list(combinations(range(m),2))
        for c in combinations_with_replacement((1,2,3),m):
            if sum(c)!=5:continue
            assert capacity(c)<=6
            v=tuple(i for i,n in enumerate(c)for _ in range(n))
            for k in range(1<<len(p)):
                e=tuple(f for j,f in enumerate(p)if k>>j&1)
                if any(d+sum(i in f for f in e)>3 for i,d in enumerate(c)):continue
                x=mask(v,e)
                if x.bit_count()>=4:yield c,v,e,x

def configs():
    t={}
    for c,l,a,x in sides():
        for v in set(permutations(l)):
            t.setdefault(mask(v,a),set()).add((c,v,a))
    for c,l,a,x in sides():
        for y in t:
            if x|y!=1023:continue
            for d,v,b in t[y]:
                if c>d or len(set(zip(l,v)))<5:continue
                yield l,v,a,b

def matching(p,a,i,j,k,h):
    e=tuple(sorted((p[i],p[j])))
    f=tuple(sorted((p[k],p[h])))
    return e!=f and e[0]!=e[1] and f[0]!=f[1] and e not in a and f not in a

def match(p,a,i,j,k,h):
    return matching(p,a,i,j,k,h) or matching(p,a,i,k,j,h) or matching(p,a,i,h,j,k)

def audit():
    counts=Counter()
    star=((0,1),(0,2))
    link=((1,2),)
    for l,v,a,b in configs():
        counts['all']+=1
        if any(match(l,a,*s) and match(v,b,*s) for s in combinations(range(5),4)):
            counts['four']+=1
            continue
        assert sorted(v)==[0,1,1,2,2]
        if len(set(l))==3:
            assert l==(0,1,1,2,2) and v[0]==0
            assert (a,b) in ((star,link),(link,star))
            counts['six sites']+=1
        else:
            assert l==tuple(range(5)) and b==star
            assert a==tuple((i,j) for i,j in pairs if v[i]*v[j]==2)
            counts['eight sites']+=1
    assert counts=={'all':1478,'four':1440,'six sites':8,'eight sites':30}
    q=[-30,0,1,2,3,4]
    d=[3,3,3,1,3,3]
    assert solve(q,d,5)==2924 and solve(q,d,4)==2974
    print('PASS',counts,2924,2974)

if __name__=='__main__':
    assert __debug__
    audit()
