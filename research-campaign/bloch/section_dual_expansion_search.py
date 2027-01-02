"""Greedy exact support expansion toward weak-endpoint price deficits."""
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from section_dual_augmented_frontier import add_weight, refine, score


CASES = (
    ((Q(81, 16000), Q(99999, 100000)),
     (Q(33, 4000), Q(99999, 100000)), Q(193, 200)),
    ((Q(1, 1000), Q(99999, 100000)),
     (Q(1, 1000), Q(1, 2)), Q(99, 100)),
)
FACTORS = tuple(map(Q, ('1/2', '1', '3/2')))


def ranked_rows(key, conditional, current):
    nearby = sorted(conditional,
                    key=lambda k: abs(k[0] - key[0]) + abs(k[1] - key[1]))[:24]
    own = {int(i) for i, _ in current['dual']}
    rows = {}
    weights = {}
    for neighbor in nearby:
        for i, w in conditional[neighbor]['dual']:
            i, w = int(i), Q(w)
            if i < 426 and i not in own and w > 0:
                rows[i] = rows.get(i, 0) + 1
                weights.setdefault(i, []).append(w)
    ranked = sorted(rows, key=lambda i: (-rows[i], -sum(weights[i]), i))
    return ranked, weights, rows


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        from section_dual_rescale import candidate
        current = candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        current = refine(current, target, 16, 4)
        start = score(current, target)
        bound = reprice(key, point_lower52(plain[key], R) if key in plain else Q(-1),
                        conditional.get(key), target, STRIP_START)
        stage_reports = []
        total_tested = 0
        for stage in range(2):
            ranked, weights, frequencies = ranked_rows(key, conditional, current)
            chosen_rows = ranked[:12]
            best_score, best_trial, best_info = score(current, target), None, None
            tested = 0
            for index in chosen_rows:
                vals = sorted(weights[index])
                median = vals[len(vals) // 2]
                for factor in FACTORS:
                    trial = add_weight(current, index, median * factor)
                    trial_score = score(trial, target)
                    tested += 1
                    if trial_score > best_score:
                        best_score, best_trial = trial_score, trial
                        best_info = (index, frequencies[index], median, factor)
            total_tested += tested
            stage_reports.append((tested, best_score > score(current, target), best_info))
            if best_trial is None:
                break
            current = best_trial
        result = score(current, target)
        assert start <= result < bound and result < target
        assert all(Q(w) >= 0 for _, w in current['dual'])
        print('endpoint', tuple(map(str, key)), 'starting score', float(start),
              'stages (candidate count, strict gain, row data)', stage_reports,
              'total exact candidates', total_tested, flush=True)
        print('exact gain fraction', str(result - start),
              'gain display', float(result - start),
              'exact endpoint deficit', bound > result,
              'exact target deficit', target > result,
              'result score', float(result), flush=True)


if __name__ == '__main__':
    run()
