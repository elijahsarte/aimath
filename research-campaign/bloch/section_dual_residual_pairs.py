"""Small exact pair search for residual-correlated dual support additions."""
from fractions import Fraction as Q
from itertools import combinations

from angular_threshold import STRIP_START, WITNESS
import joint18 as j
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD, hybrid
from section_dual_augmented_frontier import refine
from section_dual_expansion_search import CASES
from section_dual_residual_guided import residual, row_feature
from section_dual_rescale import candidate


FACTOR_PAIRS = tuple(tuple(map(Q, p)) for p in
                     (('1', '1'), ('1/2', '1'), ('1', '1/2'),
                      ('3/2', '1'), ('1', '3/2'), ('1/2', '1/2')))


def dot(x, y):
    return sum(a * c + b * d for (a, b), (c, d) in zip(x, y))


def add_weight(record, index, weight):
    assert weight > 0
    out = dict(record)
    out['dual'] = list(record['dual']) + [[index, str(weight)]]
    assert len({int(i) for i, _ in out['dual']}) == len(out['dual'])
    assert all(Q(w) >= 0 for _, w in out['dual'])
    return out


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        current = candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        current = refine(current, target, 16, 4)
        base_score = hybrid(current) + (target - THRESHOLD) * sum(
            map(Q, current['lambda']))
        endpoint_bound = reprice(
            key, point_lower52(plain[key], R) if key in plain else Q(-1),
            conditional.get(key), target, STRIP_START)
        assert base_score < endpoint_bound and base_score < target

        base_residual = residual(current)
        atoms, _ = j.triple(*key)
        present = {int(i) for i, _ in current['dual']}
        ranked = []
        for index in range(426):
            if index in present:
                continue
            feature, rhs = row_feature(index, atoms, current.get('extra', []))
            d = dot(base_residual, feature)
            norm = dot(feature, feature)
            if d < 0 and norm > 0:
                ranked.append((-Q(d * d, norm), rhs, index, feature))
        ranked.sort()
        chosen = ranked[:4]
        best_score, best_info = base_score, None
        tested = 0
        feasible_pairs = 0
        for (_, _, i, fi), (_, _, k, fk) in combinations(chosen, 2):
            g11, g12, g22 = dot(fi, fi), dot(fi, fk), dot(fk, fk)
            d1, d2 = dot(base_residual, fi), dot(base_residual, fk)
            det = g11 * g22 - g12 * g12
            if det <= 0:
                continue
            wi = Q(-d1 * g22 + d2 * g12) / det
            wk = Q(-d2 * g11 + d1 * g12) / det
            if wi <= 0 or wk <= 0:
                continue
            assert type(wi) is Q and type(wk) is Q
            feasible_pairs += 1
            for ai, ak in FACTOR_PAIRS:
                trial = add_weight(add_weight(current, i, ai * wi), k, ak * wk)
                # Replay the actual hybrid certificate, not the quadratic model.
                value = hybrid(trial) + (target - THRESHOLD) * sum(
                    map(Q, trial['lambda']))
                tested += 1
                if value > best_score:
                    best_score = value
                    best_info = (i, k, wi.numerator.bit_length(), wi.denominator.bit_length(),
                                 wk.numerator.bit_length(), wk.denominator.bit_length(), ai, ak)
        assert best_score < endpoint_bound and best_score < target
        assert len(chosen) <= 4 and tested <= 36
        print('endpoint', tuple(map(str, key)), 'candidates',
              [(x[2], str(-x[0])) for x in chosen],
              'positive joint centers', feasible_pairs, 'exact hybrid replays', tested,
              'best', best_info, flush=True)
        print('exact score gain sign', best_score > base_score,
              'exact gain fraction', str(best_score-base_score),
              'gain display', float(best_score-base_score),
              'strict endpoint deficit', endpoint_bound > best_score,
              'strict target deficit', target > best_score,
              'result score', float(best_score), flush=True)


if __name__ == '__main__':
    run()
