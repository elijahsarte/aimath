"""Bounded exact two-row joint reweight search at weak endpoints.

Starts from the published 8-row, 2-pass coordinate candidates, then jointly
tests rational multiplier factors for the two largest active rows.  No source
row, lambda, or extra-row data is changed.
"""
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from section_dual_coordinate import replace_weight, row_score
from section_dual_rescale import candidate as scaled_candidate


FACTORS = tuple(map(Q, ('1/2', '3/4', '9/10', '19/20', '1',
                        '21/20', '11/10', '5/4', '3/2')))
CASES = (
    ((Q(81, 16000), Q(99999, 100000)),
     (Q(33, 4000), Q(99999, 100000)), Q(193, 200)),
    ((Q(1, 1000), Q(99999, 100000)),
     (Q(1, 1000), Q(1, 2)), Q(99, 100)),
)


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        current = scaled_candidate(source, key, scale,
                                   tuple(map(Q, source['lambda'])))
        source_indices = tuple(int(i) for i, _ in current['dual'])
        source_extras = current.get('extra', [])

        # Reproduce the established 8x2 coordinate initialization exactly.
        selected = sorted(current['dual'], key=lambda x: Q(x[1]), reverse=True)[:8]
        for _ in range(2):
            for index, _weight in selected:
                index = int(index)
                old = next(Q(w) for i, w in current['dual'] if int(i) == index)
                best = (row_score(current, target), old)
                for factor in FACTORS:
                    trial = replace_weight(current, index, old * factor)
                    score = row_score(trial, target)
                    if score > best[0]:
                        best = (score, old * factor)
                if best[1] != old:
                    current = replace_weight(current, index, best[1])

        baseline = reprice(key, point_lower52(plain[key], R) if key in plain else Q(-1),
                           conditional.get(key), target, STRIP_START)
        start_score = row_score(current, target)
        top = [int(i) for i, _ in sorted(
            current['dual'], key=lambda x: Q(x[1]), reverse=True)[:2]]
        weights = {i: next(Q(w) for j, w in current['dual'] if int(j) == i)
                   for i in top}
        best_score, best = start_score, None
        tested = 0
        for f0 in FACTORS:
            for f1 in FACTORS:
                trial = replace_weight(current, top[0], weights[top[0]] * f0)
                trial = replace_weight(trial, top[1], weights[top[1]] * f1)
                score = row_score(trial, target)
                tested += 1
                if score > best_score:
                    best_score, best = score, (f0, f1)

        assert tuple(int(i) for i, _ in current['dual']) == source_indices
        assert current.get('extra', []) == source_extras
        assert all(Q(w) >= 0 for _, w in current['dual'])
        assert start_score < baseline and start_score < target
        assert best_score < baseline and best_score < target
        print('endpoint', tuple(map(str, key)), 'joint pairs tested', tested,
              'rows', top, flush=True)
        print('exact joint gain sign', best_score > start_score,
              'joint gain', float(best_score - start_score),
              'improving factors', best, flush=True)
        print('exact target deficit positive', target > best_score,
              'exact baseline deficit positive', baseline > best_score,
              'baseline score unchanged', baseline, flush=True)


if __name__ == '__main__':
    run()
