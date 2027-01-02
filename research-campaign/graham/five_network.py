"""OpenAI Codex. Certify simultaneous routing under arbitrary far-site identifications."""
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from functools import cache

def route(rows,p,goals,direct=None,transit=False):
    cap={}
    def edge(a,b,n):
        cap.setdefault(a,{})[b]=n
        cap.setdefault(b,{}).setdefault(a,0)
    for i in range(18):
        if rows[i]<0:continue
        a=p[i]
        edge(a,a+20,1)
        if i<6:
            edge(61+i,a+20,6)
            edge(60,61+i,1)
        else:
            b=p[(i-6)//2]
            edge(b+20,a,6)
            edge(a+20,b,6)
        if direct and i<6:
            for t in direct[i]:edge(a+20,40+t,6)
        else:
            edge(a+20,40+rows[i],6)
    if transit:
        for j in range(4):
            if j in goals:continue
            # Unused gateways may spend their one spare returning to a far site.
            edge(40+j,50+j,1)
            for y in set(p):
                if 40+j in cap.get(y+20,{}):
                    edge(50+j,y,6)
    for j in goals:edge(40+j,70,3)
    for _ in range(6):
        parent={60:None}
        q=[60]
        for u in q:
            for v,n in cap[u].items():
                if n and v not in parent:
                    q.append(v)
                    parent[v]=u
            if 70 in parent:break
        if 70 not in parent:return None
        u=70
        while u!=60:
            v=parent[u]
            cap[v][u]-=1
            cap[u][v]+=1
            u=v
    return [a for a in set(p) if a in cap and not cap[a][a+20]]

def resolve(rows):
    @cache
    def visit(p):
        for a,b in combinations(range(4),2):
            taken=route(rows,p,(a,b))
            if taken is None:continue
            for x,y in combinations(taken,2):
                q=tuple(min(x,y) if z in (x,y) else z for z in p)
                if any(q[i] in (q[6+2*i],q[7+2*i]) or q[6+2*i]==q[7+2*i] for i in range(6)):continue
                if any(q[i]<6 and rows[i]!=rows[q[i]] for i in range(18)):continue
                z=visit(q)
                if z:return z
            return None
        return p
    return visit(tuple(range(18))),visit.cache_info().currsize

def check():
    c=Counter()
    opts=[list(combinations([j for j in range(4) if j!=i],2)) for i in range(4)]
    for p,q,r,s in product(combinations_with_replacement(opts[0],2),combinations_with_replacement(opts[1],2),opts[2],opts[3]):
        x=(0,0,1,1,2,3)+sum(p+q+(r,s),())
        bad,n=resolve(x)
        if bad and not c['miss']:print(x,bad,flush=True)
        c['miss']+=bool(bad)
        c['cases']+=1
        c['visited']+=n
    assert c['cases']==324 and c['miss']==0
    print(c)

if __name__=='__main__':
    assert __debug__
    check()
