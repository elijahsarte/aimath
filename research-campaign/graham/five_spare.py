"""OpenAI Codex. Three direct columns plus a vacant gateway to a spare exit."""
from five_network import combinations,combinations_with_replacement,product,Counter,cache

def route(rows,p,gates,goals):
    cap={}
    def edge(a,b,n):
        cap.setdefault(a,{})[b]=n
        cap.setdefault(b,{}).setdefault(a,0)
    for i,a in enumerate(p):
        edge(a,a+20,1)
        if i<6:
            edge(61+i,a+20,6)
            edge(60,61+i,1)
        else:
            b=p[(i-6)//2]
            edge(b+20,a,6)
            edge(a+20,b,6)
        edge(a+20,40+gates[i],6)
    for j in set(gates)-set(goals)-{3}:
        edge(40+j,50+j,1)
        for y in set(p):
            if 40+j in cap[y+20]:
                edge(50+j,y,6)
    for j in goals:edge(40+j,70,3 if j<3 else 2)
    for _ in range(5 if 3 in goals else 6):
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
    far=[a for a in set(p) if not cap[a][a+20]]
    return far

def resolve(rows):
    @cache
    def visit(p):
        for goals in combinations(range(4),2):
            far=route(rows,p,rows,goals)
            if far is None:continue
            for x,y in combinations(far,2):
                q=tuple(min(x,y) if z in (x,y) else z for z in p)
                if any(q[i] in (q[6+2*i],q[7+2*i]) or q[6+2*i]==q[7+2*i] for i in range(6)):continue
                if any(q[i]<6 and rows[i]!=rows[q[i]] for i in range(18)):continue
                z=visit(q)
                if z:return z
            return None
        return p
    return visit(tuple(range(18))),visit.cache_info().currsize

def check():
    counts=Counter()
    opts=[list(combinations([j for j in range(4) if j!=i],2)) for i in range(3)]
    for choices in product(*(combinations_with_replacement(o,2) for o in opts)):
        rows=(0,0,1,1,2,2)+sum(sum(choices,()),())
        z,n=resolve(rows)
        if z and not counts['miss']:print(rows,z,flush=True)
        counts['miss']+=bool(z)
        counts['patterns']+=1
        counts['states']+=n

    assert counts=={"states":1117,"patterns":216,"miss":0}
    print(counts)
if __name__=='__main__':
    assert __debug__
    check()
