"""OpenAI Codex. Check the explicit conditioned matrix with exact arithmetic."""

from collections import Counter

from degree_three import n
from one_five import initial
from one_four import star


def verify_inverse(rows, neighbors, residual_degree, inverse, surplus):
    residual_edges = sum(residual_degree) // 2
    assert residual_edges > 0
    assert all(residual_degree[i] == rows[i][0] - (i in neighbors) for i in range(n - 1))
    assert residual_degree[-1] == 0 and len(neighbors) == rows[-1][0]
    total = sum(inverse)
    weighted = sum(d * q for d, q in zip(residual_degree, inverse))
    r = [4 * u - 1 for _, u in rows]
    for i, d in enumerate(residual_degree):
        star_neighbors = (sum(inverse[j] for j in neighbors) if i == n - 1 else
                          inverse[-1] if i in neighbors else 0)
        result = (24 - 4 * d) * inverse[i] - total + 4 * star_neighbors
        assert residual_edges * (r[i] - result) == 4 * d * weighted
    assert sum(a * b for a, b in zip(r, inverse)) == surplus + n


if __name__ == "__main__":
    counts = Counter()
    for _, m, _, rows, s, q, t in initial():
        if m == 5:
            continue
        for neighbors, degrees_inverse, degree, surplus in star(m, rows, s, q, t):
            verify_inverse(rows, neighbors, degree, degrees_inverse, surplus)
            counts[m] += 1
    assert sum(counts.values()) == 923
    print(sum(counts.values()), sorted(counts.items()))
