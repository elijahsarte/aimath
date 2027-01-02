"""OpenAI Codex. Quotient duplicate sample rows before a refined Gram search."""
from fractions import Fraction as Q
from itertools import combinations
from tempfile import TemporaryDirectory

from section_dual_pair_recipe import base, replay, solve
from radius_dual47 import selected_row
from circular52 import grouped_rows


def run(directory):
    target, _ = base.WITNESS
    plain, conditional = base.records()
    for key, donor, scale in base.CASES:
        payload = base.read_cache(base.cache_file(directory, key))
        row = payload['record']
        initial = base.replay_score(row, target)
        assert initial == payload['pair_score']
        price = base.reprice(key, base.point_lower52(plain[key], base.R)
                             if key in plain else Q(-1), conditional.get(key),
                             target, base.STRIP_START)
        atoms, _ = base.j.triple(*key)
        extras = row.get('extra', [])
        tags = [selected_row(i, atoms, extras) for i in range(426)]
        ranked = base.rank_rows(row, key)
        for a, b in ((ranked[0], ranked[1]), (ranked[2], ranked[3])):
            i, j = a[2], b[2]
            assert tags[i] == tags[j] and tags[i][0] == 'sample' and a[3] == b[3]
            split = base.add_weight(base.add_weight(row, i, Q(1, 17)), j, Q(1, 19))
            merged = base.add_weight(row, i, Q(1, 17)+Q(1, 19))
            assert grouped_rows(split) == grouped_rows(merged)
            assert base.replay_score(split, target) == base.replay_score(merged, target)
        assert ranked[0][5]*ranked[2][5] > base.dot(ranked[0][3], ranked[2][3])**2

        present = {int(i) for i, _ in row['dual']}
        seen = {selected_row(i, atoms, extras) for i in present}
        residual = base.residual(row)
        pool = []
        for i, tag in enumerate(tags):
            if tag in seen:
                continue
            seen.add(tag)
            feature, rhs = base.row_feature(i, atoms, extras)
            corr, norm = base.dot(residual, feature), base.dot(feature, feature)
            if corr < 0 and norm > 0:
                pool.append((-Q(corr*corr, norm), rhs, i, feature, corr, norm))
        chosen = sorted(pool)[:4]
        assert len(chosen) == 4
        counts, optimal = [0]*4, []
        best = [(initial, (), Q(0))]*4
        for size in range(1, 5):
            for subset in combinations(chosen, size):
                ids = tuple(a[2] for a in subset)
                gram = [[base.dot(a[3], b[3]) for b in subset] for a in subset]
                w = solve(gram, [-a[4] for a in subset])
                if not w or min(w) <= 0:
                    continue
                counts[size-1] += 1
                if all(a[4] + sum(base.dot(a[3], b[3])*v for b, v in zip(subset, w)) >= 0
                       for a in chosen):
                    optimal.append(ids)
                for factor in (Q(1, 16), Q(3, 16), Q(1, 2), Q(1)):
                    trial = row
                    for i, v in zip(ids, w):
                        trial = base.add_weight(trial, i, factor*v)
                    assert trial['dual'][:-size] == row['dual']
                    assert trial['lambda'] == row['lambda'] and trial.get('extra', []) == extras
                    score = base.replay_score(trial, target)
                    assert score < price and score < target
                    best[size-1] = max(best[size-1], (score, ids, factor))
        assert optimal
        print('endpoint', tuple(map(str, key)), 'old', [a[2] for a in ranked],
              'distinct', [a[2] for a in chosen], 'pool', len(pool),
              'positive centers', counts, 'KKT', optimal,
              'gain floors x 10^20', [((s-initial)//Q(1, 10**20), ids, str(f))
                                      for s, ids, f in best], flush=True)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        replay(tmp)
        run(tmp)
