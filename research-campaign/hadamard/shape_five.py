"""OpenAI Codex. Exact shape and dual profile tests for the degree-five case."""

from collections import Counter

from dual_four import dual_profiles
from one_five import initial, dual, refine, star
from shape_four import project, shapes


def cases(edge_counts):
    for _, m, h, rows, surplus, q, scale in initial(edge_counts):
        if m <= 5:
            continue
        for ix, residual_inverse, residual, remaining in star(m, rows, surplus, q, scale):
            if not refine(residual_inverse, residual, remaining):
                continue
            assert m == h
            labels = list(dual(m, rows))
            if labels:
                yield m, rows, ix, residual_inverse, residual, remaining, labels


def label_edge_test(rows, profile):
    """Check partition capacities forced by the norm of Zv."""
    edge_times_eight = (sum((d + u) ** 2 for d, u in rows)
                        - 24 * sum(v * v for v, _ in profile)
                        + sum(v for v, _ in profile) ** 2)
    if edge_times_eight % 8:
        return False
    if not ({v for v, _ in profile} <= {0, 1} or {v for v, _ in profile} <= {-1, 0}):
        return True
    size = sum(v != 0 for v, _ in profile)
    degree_sum = sum(d for v, d in profile if v)
    m = sum(d for _, d in profile) // 2
    inner = edge_times_eight // 8
    cross = degree_sum - 2 * inner
    outer = m - inner - cross
    other = len(profile) - size
    return (0 <= inner <= size * (size - 1) // 2
            and 0 <= cross <= size * other
            and 0 <= outer <= other * (other - 1) // 2)


def known_degree_case(profile):
    degrees = [d for _, d in profile]
    largest = max(degrees)
    return largest <= 3 or (largest == 4 and degrees.count(4) == 1)


def screen(edge_counts):
    counts = Counter()
    matches = []
    for case in cases(edge_counts):
        m, rows, ix, *_ = case
        counts[m, "stars"] += 1
        totals = [0, 0]
        for kinds, edges in shapes(*case, totals):
            result = project(rows, ix, kinds, edges)
            if result is None:
                continue
            counts[m, "projection"] += 1
            types, incidence = result
            weighted = sum(types[i][3] * types[j][3] * x
                           for i, row in enumerate(incidence) for j, x in enumerate(row))
            profiles = [w for labels in case[-1]
                        for w in dual_profiles(m, tuple(rows), labels, weighted)]
            counts[m, "profiles"] += len(profiles)
            profiles = [w for w in profiles if label_edge_test(rows, w)]
            counts[m, "label_edges"] += len(profiles)
            profiles = [w for w in profiles if not known_degree_case(w)]
            counts[m, "open_profiles"] += len(profiles)
            if profiles:
                matches.append((m, rows, types, incidence, profiles))
        counts[m, "shapes"] += totals[0]
        counts[m, "variance"] += totals[1]
    return counts, matches


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("edges", nargs="+", type=int)
    counts, matches = screen(set(parser.parse_args().edges))
    print(sorted(counts.items()), len(matches), flush=True)
    histograms = Counter((m, tuple(sorted(Counter(w).items()))) for m, _, _, _, ws in matches for w in ws)
    for entry, count in sorted(histograms.items()):
        print(entry, count, flush=True)
