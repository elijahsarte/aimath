"""OpenAI Codex. A direct residual matrix after fixing a subset of edges."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from shape_four import solve


def conditioned(degrees, known_edges, rhs):
    """Return the inverse action, residual degrees and surplus above order."""
    order = len(degrees)
    known = {tuple(sorted(edge)) for edge in known_edges}
    assert len(known) == len(known_edges) and all(0 <= i < j < order for i, j in known)
    incidences = Counter(i for edge in known for i in edge)
    residual = [d - incidences[i] for i, d in enumerate(degrees)]
    assert all(d >= 0 for d in residual)
    total = sum(residual)
    assert total % 2 == 0
    scale = max(1, total // 2)
    rows = [
        [
            scale * ((order + 1 - 4 * d) * (i == j) - 1
                     + 4 * (tuple(sorted((i, j))) in known))
            + 4 * d * other
            for j, other in enumerate(residual)
        ]
        for i, d in enumerate(residual)
    ]
    numerators, determinant = solve(rows, [scale * x for x in rhs])
    q = tuple(Fraction(x, determinant) for x in numerators)
    return q, residual, sum(a * b for a, b in zip(q, rhs)) - order


def check():
    # Keep diagonal shift 24 for the small synthetic graphs using isolated padding.
    order = 23
    edges = list(combinations(range(5), 2))
    rhs = [4 * (t % 3) - 5 for t in range(order)]
    tested = 0
    for bits in range(1 << len(edges)):
        present = [e for i, e in enumerate(edges) if bits >> i & 1]
        degree = Counter(i for e in present for i in e)
        degrees = [degree[i] for i in range(order)]
        for known in (present[::2], present):
            q, residual, surplus = conditioned(degrees, known, rhs)
            remaining = sorted(set(present) - set(known))
            assert sum(residual) == 2 * len(remaining)
            per_edge = [q[a] + q[b] for a, b in remaining]
            mean = sum(per_edge) / len(remaining) if remaining else 0
            for i in range(order):
                gram_q_i = 24 * q[i] - sum(q) + 4 * sum(
                    q[b if i == a else a] for a, b in present if i in (a, b)
                )
                error = 4 * sum(value - mean for edge, value in zip(remaining, per_edge)
                                if i in edge)
                assert gram_q_i - error == rhs[i]
            assert surplus == sum(a * b for a, b in zip(q, rhs)) - order
            tested += 1
    assert tested == 2048
    return tested


if __name__ == "__main__":
    print(check())
