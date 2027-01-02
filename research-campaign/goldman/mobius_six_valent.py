"""OpenAI Codex. Whole-domain exact phase certificates for valence six."""

from mobius_five_valent import finite_degree, uniform_degree_tail


if __name__ == "__main__":
    p, split = 6, 100
    print(f"Uniform m ≥ {split}", *uniform_degree_tail(p, split), flush=True)
    leaves, depth = 0, 0
    for m in range(2, split):
        degree_leaves, degree_depth = finite_degree(p, m)
        leaves += degree_leaves
        depth = max(depth, degree_depth)
        if m % 10 == 0:
            print(m, leaves, depth, flush=True)
    print(f"Verified {leaves} finite-degree leaves, depth ≤ {depth}")
