"""Use one replayable move plan for every stock dominating its requirements."""

from geodesic_demands import replay_plan


class PlanPool:
    def __init__(self, adjacency, root):
        self.adjacency = adjacency
        self.root = root
        self.plans = {}

    def add(self, moves):
        need = [0] * len(self.adjacency)
        need[self.root] = 1
        for source, destination, packets in reversed(moves):
            need[source] += 2 * packets
            need[destination] = max(0, need[destination] - packets)
        sparse = tuple((v, n) for v, n in enumerate(need) if n)
        mask = sum(1 << v for v, _ in sparse)
        plans = self.plans.setdefault(mask, {})
        if sparse not in plans:
            replay_plan(self.adjacency, self.root, need, moves)
            plans[sparse] = moves

    def find(self, stock):
        mask = sum(1 << v for v, n in enumerate(stock) if n)
        if len(self.plans) <= 1 << mask.bit_count():
            matches = (m for m in self.plans if m & mask == m)
        else:
            matches = (m for m in submasks(mask) if m in self.plans)
        for m in matches:
            for requirement, moves in self.plans[m].items():
                if all(stock[v] >= n for v, n in requirement):
                    return moves
        return None


def submasks(mask):
    chosen = mask
    while chosen:
        yield chosen
        chosen = (chosen - 1) & mask
