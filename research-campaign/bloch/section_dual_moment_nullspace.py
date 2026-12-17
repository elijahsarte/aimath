"""Exact LP-style reoptimization preserving low residual moments and mass."""
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
import joint18 as j
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD
from radius_dual47 import selected_row
from section_dual_augmented_frontier import refine, score
from section_dual_expansion_search import CASES
from section_dual_rescale import candidate


MOMENT_CUTOFF = 12
MAX_DIRECTIONS = 4


def row_moment_vector(index, atoms, extra):
    kind, z, eta, rhs = selected_row(index, atoms, extra)
    values = []
    power = (Q(1), Q(0))
    for k in range(1, MOMENT_CUTOFF + 1):
        power = j.mul(power, z)
        if k < 2:
            continue
        if kind == 'a2':
            value = z if k == 2 else (Q(0), Q(0))
        else:
            value = j.mul(eta, power)
        values.extend(value)
    return [Q(1)] + list(map(Q, values)), Q(rhs)


def rref(matrix):
    a = [list(map(Q, row)) for row in matrix]
    m, n = len(a), len(a[0])
    pivots = []
    r = 0
    for col in range(n):
        pivot = next((i for i in range(r, m) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        scale = a[r][col]
        a[r] = [x / scale for x in a[r]]
        for i in range(m):
            if i == r or not a[i][col]:
                continue
            factor = a[i][col]
            a[i] = [x - factor * y for x, y in zip(a[i], a[r])]
        pivots.append(col)
        r += 1
        if r == m:
            break
    return a, pivots


def direction_candidates(weights, costs, reduced, pivots):
    n = len(weights)
    free = [i for i in range(n) if i not in set(pivots)]
    candidates = []
    for f in free:
        d = [Q(0)] * n
        d[f] = Q(1)
        for r, p in enumerate(pivots):
            d[p] = -reduced[r][f]
        slope = sum(c * x for c, x in zip(costs, d))
        if not slope:
            continue
        if slope > 0:
            d = [-x for x in d]
            slope = -slope
        limits = [w / -x for w, x in zip(weights, d) if x < 0]
        if not limits:
            continue
        alpha = min(limits)
        drop = -alpha * slope
        if drop > 0:
            candidates.append((drop, alpha, d, f))
    return sorted(candidates, key=lambda x: x[0], reverse=True)[:MAX_DIRECTIONS]


def run():
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        current = candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        current = refine(current, target, 16, 4)
        base_score = score(current, target)
        endpoint_bound = reprice(
            key, point_lower52(plain[key], R) if key in plain else Q(-1),
            conditional.get(key), target, STRIP_START)
        atoms, _ = j.triple(*key)
        indexed = list(current['dual'])
        vectors, costs = zip(*(row_moment_vector(int(i), atoms, current.get('extra', []))
                               for i, _ in indexed))
        weights = [Q(w) for _, w in indexed]
        matrix = [[vectors[col][r] for col in range(len(vectors))]
                  for r in range(len(vectors[0]))]
        reduced, pivots = rref(matrix)
        assert len(pivots) < len(weights)
        directions = direction_candidates(weights, list(costs), reduced, pivots)
        best_score, best_record, reports = base_score, None, []
        before_moments = [sum(a * w for a, w in zip(row, weights)) for row in matrix]
        base_cost = sum(c * w for c, w in zip(costs, weights))
        for predicted_drop, alpha, direction, free_col in directions:
            new_weights = [w + alpha * d for w, d in zip(weights, direction)]
            assert all(w >= 0 for w in new_weights)
            after_moments = [sum(a * w for a, w in zip(row, new_weights)) for row in matrix]
            assert before_moments == after_moments
            new_cost = sum(c * w for c, w in zip(costs, new_weights))
            assert new_cost < base_cost and base_cost - new_cost == predicted_drop
            trial = dict(current)
            trial['dual'] = [[int(indexed[i][0]), str(w)]
                             for i, w in enumerate(new_weights) if w > 0]
            value = score(trial, target)
            # Keep the exact checks above, but avoid printing thousand-digit
            # rationals for a diagnostic sweep. The numerator/denominator bit
            # lengths still identify the scale of the exact predicted drop.
            reports.append((free_col, float(predicted_drop),
                            predicted_drop.numerator.bit_length(),
                            predicted_drop.denominator.bit_length(),
                            value > base_score, float(value - base_score),
                            sum(w == 0 for w in new_weights)))
            if value > best_score:
                best_score, best_record = value, trial
        assert best_score < endpoint_bound and best_score < target
        print('endpoint', tuple(map(str, key)), 'support', len(weights),
              'moment constraints', len(matrix), 'rank', len(pivots),
              'free basis size', len(weights) - len(pivots),
              'tested feasible descent directions', reports, flush=True)
        print('exact verifier gain', best_score > base_score,
              'exact gain fraction', str(best_score - base_score),
              'gain display', float(best_score - base_score),
              'exact endpoint deficit', endpoint_bound > best_score,
              'exact target deficit', target > best_score,
              'best score', float(best_score), flush=True)


if __name__ == '__main__':
    run()
