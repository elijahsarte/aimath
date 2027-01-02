"""OpenAI Codex. Exact Möbius phase certificates for valences six through ten."""

from mobius_five_valent import finite_degree, uniform_degree_tail


if __name__ == "__main__":
    for p, split in ((6, 100), (7, 80), (8, 80), (9, 80), (10, 80)):
        high_leaves, high_depth = uniform_degree_tail(p, split)
        low_leaves, low_depth = 0, 0
        for m in range(2, split):
            degree_leaves, degree_depth = finite_degree(p, m)
            low_leaves += degree_leaves
            low_depth = max(low_depth, degree_depth)
        print(f"p={p} m<{split}: {low_leaves} leaves, depth {low_depth}; "
              f"m≥{split}: {high_leaves} leaves, depth {high_depth}", flush=True)
