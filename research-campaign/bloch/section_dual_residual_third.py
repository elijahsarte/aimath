"""Exact sequential third-row search after the residual-directed best pair."""
from fractions import Fraction as Q
from itertools import combinations

from angular_threshold import STRIP_START, WITNESS
import joint18 as j
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD, hybrid
from section_dual_augmented_frontier import refine
from section_dual_expansion_search import CASES
from section_dual_residual_guided import residual, row_feature
from section_dual_residual_pairs import FACTOR_PAIRS, add_weight, dot
from section_dual_rescale import candidate


PAIR_FACTORS = tuple(tuple(map(Q, p)) for p in
                     (('1', '1'), ('1/2', '1'), ('1', '1/2'),
                      ('3/2', '1'), ('1', '3/2'), ('1/2', '1/2')))
THIRD_FACTORS = tuple(map(Q, ('1/2', '1', '3/2')))


def rank_rows(record, key):
    target_residual = residual(record)
    atoms, _ = j.triple(*key)
    present = {int(i) for i, _ in record['dual']}
    ranked = []
    for index in range(426):
        if index in present:
            continue
        feature, rhs = row_feature(index, atoms, record.get('extra', []))
        corr, norm = dot(target_residual, feature), dot(feature, feature)
        if corr < 0 and norm > 0:
            ranked.append((-Q(corr * corr, norm), rhs, index, feature, corr, norm))
    ranked.sort()
    return ranked[:4]


def replay_score(record, target):
    return hybrid(record) + (target - THRESHOLD) * sum(map(Q, record['lambda']))


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        current = candidate(conditional[donor], key, scale,
                            tuple(map(Q, conditional[donor]['lambda'])))
        current = refine(current, target, 16, 4)
        endpoint_bound = reprice(
            key, point_lower52(plain[key], R) if key in plain else Q(-1),
            conditional.get(key), target, STRIP_START)
        starting_score = replay_score(current, target)
        assert starting_score < endpoint_bound and starting_score < target
        before_lambda = tuple(map(Q, current['lambda']))
        before_extra = list(current.get('extra', []))

        # Reproduce the exact best two-row search and retain its winning record.
        ranked = rank_rows(current, key)
        best_pair, best_pair_score, pair_info = current, starting_score, None
        pair_trials = 0
        for (_, _, i, fi, _, _), (_, _, k, fk, _, _) in combinations(ranked, 2):
            g11, g12, g22 = dot(fi, fi), dot(fi, fk), dot(fk, fk)
            d1, d2 = dot(residual(current), fi), dot(residual(current), fk)
            det = g11 * g22 - g12 * g12
            if det <= 0:
                continue
            wi = -Q(d1 * g22 - d2 * g12) / det
            wk = -Q(d2 * g11 - d1 * g12) / det
            if wi <= 0 or wk <= 0:
                continue
            assert type(wi) is Q and type(wk) is Q
            for ai, ak in PAIR_FACTORS:
                trial = add_weight(add_weight(current, i, ai * wi), k, ak * wk)
                score = replay_score(trial, target)
                pair_trials += 1
                if score > best_pair_score:
                    best_pair, best_pair_score = trial, score
                    pair_info = (i, k, ai, ak)
        assert pair_trials <= 36
        assert best_pair_score < endpoint_bound and best_pair_score < target

        # Rerank against the exact residual of the retained pair winner.
        chosen = rank_rows(best_pair, key)
        best_triple, best_triple_score, third_info = best_pair, best_pair_score, None
        third_trials = 0
        pair_ids = {int(i) for i, _ in best_pair['dual']}
        for _potential, _rhs, index, feature, corr, norm in chosen:
            center = -Q(corr) / norm
            assert type(center) is Q and center > 0
            for factor in THIRD_FACTORS:
                trial = add_weight(best_pair, index, center * factor)
                ids = [int(i) for i, _ in trial['dual']]
                assert len(ids) == len(set(ids))
                assert all(Q(w) >= 0 for _, w in trial['dual'])
                assert tuple(map(Q, trial['lambda'])) == before_lambda
                assert trial.get('extra', []) == before_extra
                assert len(trial['dual']) == len(best_pair['dual']) + 1
                assert sum(Q(w) for _, w in trial['dual']) == (
                    sum(Q(w) for _, w in best_pair['dual']) + center * factor)
                score = replay_score(trial, target)
                third_trials += 1
                if score > best_triple_score:
                    best_triple, best_triple_score = trial, score
                    third_info = (index, factor, center.numerator.bit_length(),
                                  center.denominator.bit_length())
        assert third_trials <= 12 and pair_ids <= {int(i) for i, _ in best_triple['dual']}
        assert best_triple_score < endpoint_bound and best_triple_score < target
        print('endpoint', tuple(map(str, key)), 'pair winner', pair_info,
              'pair score', float(best_pair_score), 'pair trials', pair_trials,
              'third candidates', [row[2] for row in chosen],
              'third winner', third_info, 'third trials', third_trials, flush=True)
        print('exact sequential gain sign', best_triple_score > best_pair_score,
              'gain numerator/denominator bits',
              (best_triple_score-best_pair_score).numerator.bit_length(),
              (best_triple_score-best_pair_score).denominator.bit_length(),
              'gain display', float(best_triple_score-best_pair_score),
              'strict endpoint deficit', endpoint_bound > best_triple_score,
              'strict target deficit', target > best_triple_score,
              'final score', float(best_triple_score), flush=True)


if __name__ == '__main__':
    run()
