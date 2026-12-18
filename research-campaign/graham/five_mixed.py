"""OpenAI Codex. Four distinct active gateways with more than one choice."""
from five_network import route,cache,Counter,product,combinations,combinations_with_replacement
from itertools import permutations

def resolve(direct,rows,transit=False):
    @cache
    def visit(p):
        for goals in combinations(range(4),2):
            taken=route(rows,p,goals,direct,transit)
            if taken is None:continue
            for x,y in combinations(taken,2):
                q=tuple(min(x,y) if z in (x,y) else z for z in p)
                if any(q[i] in (q[6+2*i],q[7+2*i]) or q[6+2*i]==q[7+2*i] for i in range(6)):continue
                if any(q[i]<6 and direct[i]!=direct[q[i]] for i in range(6)):continue
                if any(q[i]<6 and rows[i] not in direct[q[i]] for i in range(6,18)):continue
                z=visit(q)
                if z:return z
            return None
        return p
    return visit(tuple(range(18))),visit.cache_info().currsize

def check():
    opts=[c for n in (1,2,3) for c in combinations(range(4),n)]
    counts=Counter()
    for direct in combinations_with_replacement(opts,6):
        if not 6<sum(map(len,direct))<=8:continue
        if not all(1<=sum(j in d for d in direct)<=2 for j in range(4)):continue
        if any(tuple(sorted(tuple(sorted(perm[i] for i in d)) for d in direct))<tuple(sorted(direct))
               for perm in permutations(range(4))):continue
        counts['profiles']+=1
        for paths in product(*[list(combinations([i for i in range(4) if i not in d],2))
                               if len(d)==1 else [(-1,-1)] for d in direct]):
            if any(a==b and u>v for a,b,u,v in zip(direct,direct[1:],paths,paths[1:])):continue
            rows=tuple(d[0] for d in direct)+sum(paths,())
            bad,n=resolve(direct,rows)
            if bad:print(direct,paths,bad,flush=True)
            counts['miss']+=bool(bad)
            counts['patterns']+=1
            counts['visits']+=n
    assert counts['profiles']==6 and counts['patterns']==603 and counts['miss']==2
    print(counts)
if __name__=='__main__':
    assert __debug__
    check()
