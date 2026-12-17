"""OpenAI Codex. Simultaneous exact phase boxes for valences 13 through 16."""
from mobius_five_valent import uniform_degree_tail
from mobius_simultaneous import simultaneous


def sweep(p):
    split = 10*p
    cuts = sorted({2, 8, 12, p, 16, 20, 24, 30, 40, 60, split})
    assert cuts[0] == 2 and cuts[-1] == split
    leaves = depth = 0
    for start, stop in zip(cuts, cuts[1:]):
        count, level = simultaneous(p, start, stop - 1)
        print(p, start, stop - 1, count, level, flush=True)
        leaves += count
        depth = max(depth, level)
    print("finite", p, split, leaves, depth, flush=True)
    assert split > 4*p
    print("uniform", p, split, *uniform_degree_tail(p, split), flush=True)


if __name__ == "__main__":
    for valence in range(13, 17):
        sweep(valence)
