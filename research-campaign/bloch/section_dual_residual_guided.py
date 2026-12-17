"""Exact residual-correlation ranking for adding a small number of dual rows."""
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
import joint18 as j
from bridge_cover import R, point_lower52, records, reprice
from radius_dual47 import D, add_product, selected_row, triple_int, powers
from section_dual_augmented_frontier import refine, score
from section_dual_expansion_search import CASES, ranked_rows
from section_dual_rescale import candidate


FACTORS = tuple(map(Q, ('1/2', '1', '3/2')))


def residual(record):
    """Copy hybrid's fixed-point residual accumulation exactly."""
    t, v = Q(record['t']), Q(record['v'])
    atoms, _ = j.triple(t, v)
    result = [[0, 0] for _ in range(j.N - 1)]
    total = Q(1)
    lam = list(map(Q, record['lambda']))
    for atom, mass, multiplier in zip(atoms, j.triple(t, v)[1], lam):
        a, b, d = triple_int((R * mass, 0))
        aa, bb, dd = triple_int((R * (mass - multiplier), 0))
        for k, (x, y) in enumerate(powers(j.scale(atom, R)), 2):
            if k % 2 == 0:
                add_product(result, k - 2, x, y, aa, bb, dd * (k + 1))
            else:
                add_product(result, k - 2, x, y, a, b, d * (k + 1))
        total += multiplier
    for index, weight in record['dual']:
        weight = Q(weight)
        kind, z, eta, _rhs = selected_row(int(index), atoms, record.get('extra', []))
        total += weight
        if kind == 'a2':
            a, b, d = triple_int(j.scale(z, weight))
            add_product(result, 0, D, 0, a, b, d)
        else:
            a, b, d = triple_int(j.scale(eta, weight))
            for k, (x, y) in enumerate(powers(z), 2):
                add_product(result, k - 2, x, y, a, b, d)
    return result


def row_feature(index, atoms, extras):
    feature = [[0, 0] for _ in range(j.N - 1)]
    kind, z, eta, rhs = selected_row(index, atoms, extras)
    if kind == 'a2':
        a, b, d = triple_int(z)
        add_product(feature, 0, D, 0, a, b, d)
    else:
        a, b, d = triple_int(eta)
        for k, (x, y) in enumerate(powers(z), 2):
            add_product(feature, k - 2, x, y, a, b, d)
    return feature, rhs


def add_weight(record, index, weight):
    assert all(int(i) != index for i, _ in record['dual']) and weight > 0
    out = dict(record)
    out['dual'] = list(record['dual']) + [[index, str(weight)]]
    assert out.get('extra', []) == record.get('extra', [])
    return out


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
        base_residual = residual(current)
        atoms, _ = j.triple(*key)
        ranked, neighbor_weights, frequencies = ranked_rows(key, conditional, current)
        candidates = []
        for index in ranked:
            feature, rhs = row_feature(index, atoms, current.get('extra', []))
            dot = sum(x * a + y * b for (x, y), (a, b) in zip(base_residual, feature))
            norm2 = sum(a * a + b * b for a, b in feature)
            if dot < 0 and norm2 > 0:
                center = -dot / norm2
                median = sorted(neighbor_weights[index])[len(neighbor_weights[index]) // 2]
                center = min(center, 4 * median)
                candidates.append((-(dot * dot / norm2), rhs, index, center,
                                   frequencies[index], median))
        candidates.sort()
        chosen = candidates[:8]
        best_score, best_info = base_score, None
        tested = 0
        for _potential, _rhs, index, center, frequency, median in chosen:
            for factor in FACTORS:
                weight = center * factor
                if weight <= 0:
                    continue
                trial = add_weight(current, index, weight)
                value = score(trial, target)
                tested += 1
                if value > best_score:
                    best_score = value
                    best_info = (index, frequency, str(center), str(median), factor)
        assert best_score < endpoint_bound and best_score < target
        print('endpoint', tuple(map(str, key)), 'starting score', float(base_score),
              'residual-aligned candidates', len(chosen), 'exact rows/factors',
              tested, 'selected row', best_info, flush=True)
        print('exact gain sign', best_score > base_score,
              'exact gain fraction', str(best_score - base_score),
              'gain display', float(best_score - base_score),
              'exact endpoint deficit', endpoint_bound > best_score,
              'exact target deficit', target > best_score,
              'result score', float(best_score), flush=True)


if __name__ == '__main__':
    run()
