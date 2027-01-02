"""OpenAI Codex. A certificate that the order twelve fiber route stops at seven."""
from itertools import product


def replay():
    near = [("near", i) for i in range(5)]
    far = [("far", i) for i in range(5)]
    root, corner = ("root", 0), ("corner", 0)
    stock = {vertex: 1 for vertex in near + far}
    stock.update({root: 0, corner: 5, far[0]: 15})
    initial = stock.copy()
    weight = {root: 8, corner: 1}
    weight.update({a: 4 for a in near})
    weight.update({b: 2 for b in far})
    edges = {frozenset((a,root)) for a in near}
    for i,b in enumerate(far):
        edges.update(frozenset((b, v)) for v in
                     [near[i], near[(i+1)%5], corner, *far[:i]])
    assert sum(initial.values()) == 29
    assert sum((c+1)//2 for c in initial.values()) == 20
    assert sum(initial[v]*weight[v] for v in initial) == 63
    for edge in edges:
        u,v = edge
        assert max(weight[u],weight[v]) <= 2*min(weight[u],weight[v])

    def move(u,v,k):
        assert frozenset((u,v)) in edges and stock[u] >= 2*k
        stock[u] -= 2*k
        stock[v] += k

    for i in (1,2):
        move(corner,far[i],1)
    for i in (3,4):
        move(far[0],far[i],1)
    outgoing = [stock[b]//2 for b in far]
    first = next(choice for choice in product(*(range(r+1) for r in outgoing))
                 if all((1+choice[i]+outgoing[i-1]-choice[i-1]) % 2 == 0
                        for i in range(5)))
    for i,b in enumerate(far):
        move(b,near[i],first[i])
        move(b,near[(i+1)%5],outgoing[i]-first[i])
    for a in near:
        move(a,root,stock[a]//2)
    assert stock[root] == 7 and weight[root]*8 > 63
    print("mass 29, ceiling excess 8, corner 5, exact rooted reach seven")


def replay_far_route():
    left_paths = [(0,1,2,5),(0,3,4,5)]
    left_edges = {edge for path in left_paths for edge in zip(path,path[1:])}
    stock = {(0,0): 40}
    for _,y,x,_ in left_paths:
        stock[y,1] = stock[x,1] = 1

    def move(source,target,count):
        x,i = source
        y,j = target
        assert (i == j and (x,y) in left_edges) or (x == y and j == i+1)
        assert count > 0 and stock.get(source,0) >= 2*count
        stock[source] -= 2*count
        stock[target] = stock.get(target,0)+count

    for u,y,x,r in left_paths:
        move((u,0),(y,0),2)
        move((y,0),(y,1),1)
        move((y,1),(x,1),1)
        move((x,1),(r,1),1)
    move((5,1),(5,2),1)
    path = [(0,0),(1,0),(2,0),(5,0),(5,1),(5,2)]
    for k,(u,v) in enumerate(zip(path,path[1:])):
        move(u,v,16 >> k)
    move((5,2),(5,3),1)
    assert stock[5,3] == 1 and sum(stock.values()) == 1
    print("far-fiber route succeeds with forty at the corner")


if __name__ == "__main__":
    replay()
    replay_far_route()
