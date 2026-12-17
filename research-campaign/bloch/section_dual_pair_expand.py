"""Exact bounded pairwise support augmentation from the neighbor-row frontier."""
from itertools import combinations, product
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from section_dual_augmented_frontier import add_weight, refine, score
from section_dual_expansion_search import CASES, ranked_rows
from section_dual_rescale import candidate


FACTORS = tuple(map(Q, ('1/2', '1', '3/2')))


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        current = candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        current = refine(current, target, 16, 4)
        start = score(current, target)
        bound = reprice(key, point_lower52(plain[key], R) if key in plain else Q(-1),
                        conditional.get(key), target, STRIP_START)
        ranked, weights, frequencies = ranked_rows(key, conditional, current)
        rows = ranked[:4]
        medians = {i: sorted(weights[i])[len(weights[i]) // 2] for i in rows}
        best_score, best_info = start, None
        tested = 0
        for i, j in combinations(rows, 2):
            for fi, fj in product(FACTORS, repeat=2):
                trial = add_weight(current, i, medians[i] * fi)
                trial = add_weight(trial, j, medians[j] * fj)
                val = score(trial, target)
                tested += 1
                if val > best_score:
                    best_score = val
                    best_info = (i, j, fi, fj)
        assert tested == 54
        assert start <= best_score < bound and best_score < target
        assert all(Q(w) >= 0 for _, w in current['dual'])
        print('endpoint', tuple(map(str, key)), 'starting score', float(start),
              'top four new rows (index, neighbor frequency)',
              [(i, frequencies[i]) for i in rows], 'pairs tested', tested,
              'best pair', best_info, flush=True)
        print('exact strict gain', best_score > start,
              'exact gain fraction', str(best_score - start),
              'gain display', float(best_score - start),
              'exact endpoint deficit', bound > best_score,
              'exact target deficit', target > best_score,
              'result', float(best_score), flush=True)


if __name__ == '__main__':
    run()
