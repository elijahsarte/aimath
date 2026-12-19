"""OpenAI Codex. Route through a vacant junction with two empty exits."""
from itertools import combinations,product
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
            if j in goals or j==3:continue
            # Unused gateways may spend their one spare returning to a far site.
            edge(40+j,50+j,1)
            for y in set(p):
                if 40+j in cap.get(y+20,{}):
                    edge(50+j,y,6)
    for j,stock in goals.items(): edge(40+j,70,stock)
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

def resolve(direct,rows,transit=False):
    @cache
    def visit(p):
        for goals in [{i:3,j:3} for i,j in combinations(range(3),2)]+[{i:3,j:1,3:2} for i in range(3) for j in (0,1) if i!=j]:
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
    stats=Counter()
    for mixed in (None,0,2):
        d=[(i,) for i in (0,0,1,1,2,2)]
        if mixed is not None:d[2*mixed]=(mixed,3)
        ch=[list(combinations(set(range(4))-set(a),2)) if len(a)==1 else [(-1,-1)] for a in d]
        for alt in product(*ch):
            if any(alt[i]>alt[i+1] and d[i]==d[i+1] for i in (0,2,4)):continue
            rows=tuple(a[0] for a in d)+sum(alt,())
            z,n=resolve(d,rows,True)
            stats[mixed]+=1
            stats['states']+=n
            if z:
                if stats['failed']<10:print('fail',mixed,alt,z)
                stats['failed']+=1
    assert stats=={'states':2118,None:216,0:108,2:108}
    print(stats)
if __name__=='__main__':
    assert __debug__
    check()
