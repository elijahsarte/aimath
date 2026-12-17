"""OpenAI Codex. Exact joint residual minimization and separate hybrid replay."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import section_dual_residual_third as base


def solve(gram, rhs):
    """Solve a nonsingular principal subsystem over Q."""
    n = len(rhs)
    a = [list(map(Q, row)) + [Q(b)] for row, b in zip(gram, rhs)]
    for i in range(n):
        if not a[i][i]:
            # For positive semidefinite Gram matrices this implies singularity.
            return None
        assert a[i][i] > 0
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    w = [row[-1] for row in a]
    assert all(sum(x*y for x, y in zip(row, w)) == b for row, b in zip(gram, rhs))
    return w


def run(directory=None):
    target, _ = base.WITNESS
    plain, conditional = base.records()
    for key, donor, scale in base.CASES:
        source = conditional[donor]
        row = base.candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        metadata = base.cache_metadata(key, donor, scale, row)
        if directory:
            payload = base.read_cache(base.cache_file(directory, key))
            base.require_cache_metadata(payload['metadata'], metadata)
            row = payload['record']
            pair = payload['pair_info']
            base.validate_cached_pair(row, metadata, source, pair[:2] if pair else (),
                                      payload['pair_score'])
            assert base.replay_score(row, target) == payload['pair_score']
        initial = base.replay_score(row, target)
        if not directory:
            base.validate_cached_pair(row, metadata, source, (), initial)
            with TemporaryDirectory() as tmp:
                path = Path(tmp) / 'donor.json'
                base.write_cache(path, dict(metadata=metadata, record=row, score=initial))
                saved = base.read_cache(path)
                base.require_cache_metadata(saved['metadata'], metadata)
                assert saved['record'] == row
                assert base.replay_score(saved['record'], target) == saved['score'] == initial
        price = base.reprice(key, base.point_lower52(plain[key], base.R)
                             if key in plain else Q(-1), conditional.get(key),
                             target, base.STRIP_START)
        ranked = base.rank_rows(row, key)
        assert len(ranked) == 4
        gram = [[base.dot(a[3], b[3]) for b in ranked] for a in ranked]
        rhs = [-a[4] for a in ranked]
        counts = [0]*4
        best = [(initial, (), Q(0))]*4
        optimal = []
        for n in range(1, 5):
            for subset in combinations(range(4), n):
                w = solve([[gram[i][j] for j in subset] for i in subset],
                          [rhs[i] for i in subset])
                if w is None or min(w) <= 0:
                    continue
                counts[n-1] += 1
                ids = tuple(ranked[i][2] for i in subset)
                if all(sum(gram[i][j]*v for j, v in zip(subset, w)) >= rhs[i]
                       for i in range(4)):
                    optimal.append(ids)
                trial = row
                for index, value in zip(ids, w):
                    trial = base.add_weight(trial, index, value)
                assert trial['lambda'] == row['lambda']
                assert trial.get('extra', []) == row.get('extra', [])
                assert trial['dual'][:-n] == row['dual']
                for factor in (Q(1), Q(1, 2)):
                    scaled = trial if factor == 1 else row
                    if factor != 1:
                        for index, value in zip(ids, w):
                            scaled = base.add_weight(scaled, index, factor * value)
                    score = base.replay_score(scaled, target)
                    best[n-1] = max(best[n-1], (score, ids, factor))
        assert optimal
        assert all(score < min(price, target) for score, _, _ in best)
        if directory is None:
            if key[0] == Q(81, 16000):
                assert counts == [4, 5, 2, 0] and optimal == [(419, 423, 160)]
                assert best[0] == (initial + Q(242786027026023, 5*10**23), (419,), Q(1, 2))
                assert all(score == initial for score, _, _ in best[1:])
            else:
                assert counts == [4, 5, 3, 0] and optimal == [(419, 161, 0)]
                assert best[2][0] > initial and best[2][1:] == ((419, 161, 0), Q(1, 2))
                assert all(best[i][0] == initial for i in (0, 1, 3))
        print('endpoint', tuple(map(str, key)), 'rank', [a[2] for a in ranked],
              'positive centers', counts, 'KKT', optimal,
              'floor of best gains times 10^20 per size', [(int((score-initial)*10**20), ids, str(f))
                                      for score, ids, f in best], flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--load-pair-cache', type=Path)
    run(parser.parse_args().load_pair_cache)
