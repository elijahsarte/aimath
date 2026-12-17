"""OpenAI Codex. Replay the two nonbinary transpose full-star cases."""

from two_four_low import full_stars


def check():
    counts = {(m, m - 4): sum(1 for _ in full_stars(m, dual_edge_sum=m - 4)) for m in (33, 35)}
    assert counts == {(33, 29): 0, (35, 31): 0}
    return counts


if __name__ == "__main__":
    print(check())
