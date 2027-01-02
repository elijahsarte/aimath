"""Add neighboring-support rows after the exact 8x2 coordinate refinement."""
import argparse
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD, hybrid
from section_dual_coordinate import replace_weight
from section_dual_rescale import candidate as scaled_candidate


FACTORS = tuple(map(Q, ('1/2', '3/4', '9/10', '19/20', '1',
                        '21/20', '11/10', '5/4', '3/2')))
AUGMENT_FACTORS = tuple(map(Q, ('1/2', '3/4', '1', '5/4', '3/2')))
CASES = (
    ((Q(81, 16000), Q(99999, 100000)),
     (Q(33, 4000), Q(99999, 100000)), Q(193, 200), (423, 135, 288, 332)),
    ((Q(1, 1000), Q(99999, 100000)),
     (Q(1, 1000), Q(1, 2)), Q(99, 100), (396, 135, 352, 382)),
)


def score(row, target):
    return hybrid(row) + (target - THRESHOLD) * sum(map(Q, row['lambda']))


def add_weight(row, index, weight):
    out = dict(row)
    out['dual'] = list(row['dual']) + [[index, str(weight)]]
    assert len({int(i) for i, _ in out['dual']}) == len(out['dual'])
    assert all(Q(w) >= 0 for _, w in out['dual'])
    assert out.get('extra', []) == row.get('extra', [])
    return out


def refine(rows, target, row_count=8, pass_count=2):
    factors = tuple(map(Q, ('1/2', '3/4', '9/10', '19/20', '1',
                            '21/20', '11/10', '5/4', '3/2')))
    selected = sorted(rows['dual'], key=lambda x: Q(x[1]), reverse=True)[:row_count]
    for _ in range(pass_count):
        for index, _weight in selected:
            index = int(index)
            old = next(Q(w) for i, w in rows['dual'] if int(i) == index)
            best = (score(rows, target), old)
            for factor in factors:
                trial = replace_weight(rows, index, old * factor)
                value = score(trial, target)
                if value > best[0]:
                    best = (value, old * factor)
            if best[1] != old:
                rows = replace_weight(rows, index, best[1])
    return rows


def run(row_count=8, pass_count=2):
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale, indices in CASES:
        source = conditional[donor]
        current = scaled_candidate(source, key, scale,
                                   tuple(map(Q, source['lambda'])))
        current = refine(current, target, row_count, pass_count)
        base_indices = tuple(int(i) for i, _ in current['dual'])
        extras = current.get('extra', [])
        start = score(current, target)
        endpoint_bound = reprice(
            key, point_lower52(plain[key], R) if key in plain else Q(-1),
            conditional.get(key), target, STRIP_START)
        nearby = sorted(conditional,
                        key=lambda k: abs(k[0] - key[0]) + abs(k[1] - key[1]))[:12]
        best_score, best_info, tested = start, None, 0
        for index in indices:
            assert index not in base_indices and 0 <= index < 426
            weights = [Q(w) for k in nearby for i, w in conditional[k]['dual']
                       if int(i) == index and Q(w) > 0]
            assert weights
            median = sorted(weights)[len(weights) // 2]
            for factor in AUGMENT_FACTORS:
                trial = add_weight(current, index, median * factor)
                value = score(trial, target)
                tested += 1
                if value > best_score:
                    best_score = value
                    best_info = (index, median, factor)
        assert tuple(int(i) for i, _ in current['dual']) == base_indices
        assert current.get('extra', []) == extras
        assert start < endpoint_bound and start < target
        assert best_score < endpoint_bound and best_score < target
        print('endpoint', tuple(map(str, key)), f'{row_count}x{pass_count} starting score', float(start),
              'augmentation candidates', tested, 'selected', best_info, flush=True)
        print('exact gain sign', best_score > start,
              'exact gain fraction', str(best_score - start),
              'gain display', float(best_score - start),
              'exact endpoint deficit', endpoint_bound > best_score,
              'exact target deficit', target > best_score, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--rows', type=int, default=8)
    parser.add_argument('--passes', type=int, default=2)
    args = parser.parse_args()
    run(args.rows, args.passes)
