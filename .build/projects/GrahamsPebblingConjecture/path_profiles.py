"""Check the distance and location hypotheses for the endpoint path argument."""
from collections import Counter, deque
from finite_checks import LEMKE, adjacency
from nine_checks import representatives
from prism_seed import exceptional
from star_prism import CASES


def depth(graph, root):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        x = queue.popleft()
        for y in graph[x]:
            if y not in dist:
                dist[y] = dist[x]+1
                queue.append(y)
    if len(dist) != len(graph):
        raise ValueError("Disconnected")
    return dist


def check():
    for (index, r), (x, core) in CASES.items():
        rows = adjacency(8, ((a-1,b-1) for a,b in LEMKE[index]))
        dx, dr = depth(rows,x), depth(rows,r)
        if any(dx[v]+dr[v] != 3 for v in range(8)) or core[x] != 9:
            raise ValueError((index,r))
    if len(CASES) != 4:
        raise ValueError("Missing eight-vertex profiles")
    distribution = Counter()
    roots = 0
    for index, (edges, _) in representatives().items():
        rows = adjacency(9, ((a-1,b-1) for a,b in edges))
        for r in range(9):
            roots += 1
            dr = depth(rows,r)
            cores, _ = exceptional(rows, r, 2, 10)
            sites = {x for core in cores for x,pile in enumerate(core) if pile >= 2}
            if any(dr[v] > 3 for v in sites) or len(sites)>2:
                raise ValueError((index,r,sites))
            distribution[len(sites)] += 1
        print(index, roots, distribution, flush=True)
    if distribution != {0: 141, 1: 16, 2: 14}:
        raise ValueError(distribution)


if __name__ == "__main__":
    check()
