"""Necessary conditions from parallel collection in fixed pebbling trees."""
def tree_order(graph, root, parent):
    """Return children in bottom-up order and reject invalid rooted trees."""
    if len(parent) != len(graph) or parent[root] is not None:
        raise ValueError("A tree must cover the graph and leave its root parentless")
    children = [[] for _ in graph]
    for v, u in enumerate(parent):
        if v == root:
            continue
        if type(u) is not int or u not in graph[v]:
            raise ValueError(f"Invalid tree edge {v}, {u}")
        children[u].append(v)
    order = [root]
    for v in order:
        order.extend(children[v])
    if len(order) != len(graph):
        raise ValueError("The parent map has a directed cycle")
    return tuple(reversed(order)), children


def tree_route(graph, parent, root, stock):
    """Replay sending every available pair toward the tree root."""
    order, _ = tree_order(graph, root, parent)
    stock = list(stock)
    move = []
    for v in order[:-1]:
        packets = stock[v] // 2
        if packets:
            u = parent[v]
            stock[v] -= 2 * packets
            stock[u] += packets
            move.append((v, u, packets))
    return tuple(move) if stock[root] else None


class TreeCuts:
    def __init__(self, formula, stock, graph, root, height):
        self.formula = formula
        self.stock = stock
        self.graph = graph
        self.root = root
        self.height = height
        self.cache = {}

    def merge(self, first, second, cap):
        """Add contributions whose supporting subtrees are disjoint."""
        if not first:
            return second
        if not second:
            return first
        if len(first) > len(second):
            first, second = second, first
        key = first, second, cap
        if key in self.cache:
            return self.cache[key]
        row = tuple(self.formula.new() for _ in range(min(cap, len(first) + len(second))))
        self.cache[key] = row
        for supply in (first, second):
            for index, available in enumerate(supply):
                self.formula.add(-available, row[index])
        for i, a in enumerate(first, 1):
            for j, b in enumerate(second, 1):
                self.formula.add(-a, -b, row[min(i + j, cap) - 1])
                if i + j >= cap:
                    break
        return row

    def append(self, parent):
        order, children = tree_order(self.graph, self.root, parent)
        arrivals = [()] * len(self.graph)
        start = len(self.formula.clauses)
        for v in order:
            cap = 1 << self.height[v]
            row = self.stock[v][1:cap + 1]
            for child in children[v]:
                row = self.merge(row, arrivals[child][1::2][:cap], cap)
            if len(row) == cap:
                self.formula.add(-row[-1])
                row = row[:-1]
            arrivals[v] = row
        return self.formula.clauses[start:]
