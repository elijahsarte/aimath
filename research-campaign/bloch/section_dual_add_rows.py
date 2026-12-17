"""Exact bounded support augmentation using rows shared by nearby duals."""
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD, hybrid
from section_dual_rescale import candidate as scaled_candidate


CASES = (
    ((Q(81, 16000), Q(99999, 100000)),
     (Q(33, 4000), Q(99999, 100000)), Q(193, 200), (423, 135, 288, 332)),
    ((Q(1, 1000), Q(99999, 100000)),
     (Q(1, 1000), Q(1, 2)), Q(99, 100), (396, 135, 352, 382)),
)
FACTORS = tuple(map(Q, ('1/2', '3/4', '1', '5/4', '3/2')))


def score(row, target):
    return hybrid(row) + (target - THRESHOLD) * sum(map(Q, row['lambda']))


def add_weight(row, index, weight):
    out = dict(row)
    out['dual'] = list(row['dual']) + [[index, str(weight)]]
    assert len({int(i) for i, _ in out['dual']}) == len(out['dual'])
    assert all(Q(w) >= 0 for _, w in out['dual'])
    assert out.get('extra', []) == row.get('extra', [])
    return out


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale, indices in CASES:
        source = conditional[donor]
        nearby = sorted(conditional, key=lambda k: abs(k[0] - key[0]) + abs(k[1] - key[1]))[:12]
        current = scaled_candidate(source, key, scale,
                                   tuple(map(Q, source['lambda'])))
        baseline = reprice(key, point_lower52(plain[key], R) if key in plain else Q(-1),
                           conditional.get(key), target, STRIP_START)
        start = score(current, target)
        existing = {int(i) for i, _ in current['dual']}
        best_score, best_record = start, None
        tested = 0
        for index in indices:
            assert index not in existing and 0 <= index < 426
            reference_weights = [Q(w) for k in nearby for i, w in conditional[k]['dual']
                                 if int(i) == index and Q(w) > 0]
            assert reference_weights
            reference = sorted(reference_weights)[len(reference_weights) // 2]
            for factor in FACTORS:
                trial = add_weight(current, index, reference * factor)
                trial_score = score(trial, target)
                tested += 1
                if trial_score > best_score:
                    best_score = trial_score
                    best_record = (index, reference, factor)
        assert start < baseline and start < target
        assert best_score < baseline and best_score < target
        print('endpoint', tuple(map(str, key)), 'new base rows tested', tested,
              'candidate indices', indices, flush=True)
        print('exact strict gain', best_score > start,
              'gain fraction', str(best_score - start),
              'gain display', float(best_score - start),
              'selected added row (index, neighbor median, factor)', best_record,
              flush=True)
        print('exact endpoint deficit positive', baseline > best_score,
              'exact target deficit positive', target > best_score,
              'starting score', float(start), 'best score', float(best_score), flush=True)


if __name__ == '__main__':
    run()
