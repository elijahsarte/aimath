"""Exact residuals for the one-hole extension at k=t+1."""
from itertools import combinations, combinations_with_replacement


def cases(t):
    k = t+1
    for s in range(1,k//2+1):
        b = k-2*s
        m = (2,)*s+(1,)*b+(0,)*(s-1)
        assert len(m)==t
        for i,j in combinations_with_replacement(range(3),2):
            if m.count(i)<1+(i==j) or j not in m:
                continue
            h = s+(i!=2)+(j!=2)
            r = t-h
            ports = 2*s+(i==1)+(j==1)
            need = h+1-t//2
            if r<3 or h*(h-1)//2-1+ports < k*need:
                yield m,(i,j)


def color(m,types):
    t=len(m)
    k=t+1
    u=m.index(types[0])
    v=m.index(types[1],u+1 if types[0]==types[1] else 0)
    hole=tuple(sorted((u,v)))
    edges=[e for e in combinations(range(t),2) if e!=hole]
    free=[set(range(k)) for _ in m]
    ports=[]
    for u,a in enumerate(m):
        for _ in range(a):
            c=len(ports)
            free[u].remove(c)
            ports.append((u,t,c))
    assert len(ports)==k
    solution=[]
    def go():
        if not edges:
            return True
        index=min(range(len(edges)),key=lambda i: len(free[edges[i][0]]&free[edges[i][1]]))
        u,v=edges.pop(index)
        for c in sorted(free[u]&free[v]):
            free[u].remove(c)
            free[v].remove(c)
            solution.append((u,v,c))
            if go():
                return True
            solution.pop()
            free[u].add(c)
            free[v].add(c)
        edges.insert(index,(u,v))
        return False
    assert go(),(m,types)
    assert sorted((u,v) for u,v,_ in solution)==[e for e in combinations(range(t),2) if e!=hole]
    for i in range(t+1):
        colors=[c for u,v,c in solution+ports if i in (u,v)]
        assert len(set(colors))==len(colors) and set(colors)<=set(range(k))
    return ''.join('0123456789A'[c] for u,v,c in sorted(solution))


if __name__=='__main__':
    for t in range(4,12,2):
        for m,types in cases(t):
            print(t,m.count(2),*types,color(m,types),flush=True)
