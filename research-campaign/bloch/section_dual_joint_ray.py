"""OpenAI Codex. Exact ray, local grid, and face checks on the winning triple."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from section_dual_joint_three import base, solve


def run():
    target, _ = base.WITNESS
    plain, conditional = base.records()
    key, donor, scale = base.CASES[1]
    assert key == (Q(1, 1000), Q(99999, 100000))
    source = conditional[donor]
    row = base.candidate(source, key, scale, tuple(map(Q, source['lambda'])))
    initial = base.replay_score(row, target)
    price = base.reprice(key, base.point_lower52(plain[key], base.R)
                         if key in plain else Q(-1), conditional.get(key),
                         target, base.STRIP_START)
    ranked = base.rank_rows(row, key)
    chosen = [ranked[i] for i in (0, 1, 3)]
    ids = tuple(a[2] for a in chosen)
    assert ids == (419, 161, 0)
    gram = [[base.dot(a[3], b[3]) for b in chosen] for a in chosen]
    w = solve(gram, [-a[4] for a in chosen])
    assert min(w) > 0
    assert all(sum(base.dot(a[3], b[3])*v for b, v in zip(chosen, w)) >= -a[4]
               for a in ranked)

    @lru_cache(None)
    def gain(factors):
        assert len(factors) == 3 and min(factors) >= 0
        trial = row
        for i, v, s in zip(ids, w, factors):
            if s:
                trial = base.add_weight(trial, i, v*s)
        assert trial['lambda'] == row['lambda']
        assert trial.get('extra', []) == row.get('extra', [])
        n = len(row['dual'])
        assert trial['dual'][:n] == row['dual']
        assert sum(Q(x) for _, x in trial['dual'][n:]) == sum(v*s for v, s in zip(w, factors))
        score = base.replay_score(trial, target)
        assert score < price and score < target
        return score - initial

    def show(label, factors):
        print(label, tuple(map(str, factors)), 'gain floor x 10^20',
              gain(factors) // Q(1, 10**20), 'cumulative trials',
              gain.cache_info().currsize, flush=True)

    half = (Q(1, 2),)*3
    assert gain(half) // Q(1, 10**20) == 365988767469
    ray = [(Q(i, 16),)*3 for i in range(1, 17)]
    best = max(ray, key=gain)
    show('ray', best)
    for step in (Q(1, 8), Q(1, 16), Q(1, 32)):
        grid = product(*[tuple(t+d for d in (-step, Q(0), step) if t+d >= 0)
                         for t in best])
        best = max(grid, key=gain)
        show('grid step ' + str(step), best)
    assert gain(best) >= gain(half)
    for mask in product((0, 1), repeat=3):
        if 0 < sum(mask) < 3:
            show('face', tuple(s*m for s, m in zip(best, mask)))


if __name__ == '__main__':
    run()
