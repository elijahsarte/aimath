"""OpenAI Codex. Reconstruct two exact Bloch pair witnesses from small recipes.

This checks a feasible record and score. It does not prove that the search
trajectory was optimal. Use --compare-export to compare with a fresh search.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import section_dual_residual_third as base
from section_dual_augmented_frontier import FACTORS
from section_dual_joint_three import run as joint, solve


RECIPES = Path(__file__).with_suffix('.json')


def digest(obj):
    return sha256(base.canonical_json(obj).encode('ascii')).hexdigest()


def extract(payload, row):
    old = dict(row['dual'])
    new = dict(payload['record']['dual'])
    changes = [[i, str(Q(new[i])/Q(v))] for i, v in old.items() if new[i] != v]
    return dict(changes=changes, pair=list(payload['pair_info'][:2]),
                factors=list(map(str, payload['pair_info'][2:])),
                payload_sha256=digest(payload))


def reconstruct(recipe, row, metadata):
    changed = {i: Q(f) for i, f in recipe['changes']}
    top = sorted(row['dual'], key=lambda z: Q(z[1]), reverse=True)[:16]
    assert len(changed) == len(recipe['changes']) and set(changed) <= set(dict(top))
    allowed = {a*b*c*d for a, b, c, d in product(FACTORS, repeat=4)}
    assert set(changed.values()) <= allowed
    refined = dict(row, dual=[[i, str(Q(w)*changed.get(i, 1))] for i, w in row['dual']])
    ranked = base.rank_rows(refined, metadata['endpoint'])
    choices = {a[2]: a for a in ranked}
    ids = tuple(recipe['pair'])
    factors = tuple(map(Q, recipe['factors']))
    assert len(ids) == len(set(ids)) == 2 and factors in base.PAIR_FACTORS
    chosen = [choices[i] for i in ids]
    gram = [[base.dot(a[3], b[3]) for b in chosen] for a in chosen]
    weights = solve(gram, [-a[4] for a in chosen])
    assert weights and min(weights) > 0
    record = refined
    for i, f, w in zip(ids, factors, weights):
        record = base.add_weight(record, i, f*w)
    target, _ = base.WITNESS
    score = base.replay_score(record, target)
    base.validate_cached_pair(record, metadata, row, ids, score)
    assert score > base.replay_score(refined, target) > base.replay_score(row, target)
    trials = 0
    for i, a in enumerate(ranked):
        for b in ranked[:i]:
            cross = base.dot(a[3], b[3])
            v = solve([[a[5], cross], [cross, b[5]]], [-a[4], -b[4]])
            if v and min(v) > 0:
                trials += len(base.PAIR_FACTORS)
    payload = dict(metadata=metadata, record=record, pair_info=ids+factors,
                   pair_trials=trials, pair_score=score)
    assert digest(payload) == recipe['payload_sha256']
    print('verified pair', ids, 'changed donor weights', len(changed),
          'score floor x 10^20', score // Q(1, 10**20), flush=True)
    return payload


def replay(directory, compare_export=None, generate=False):
    _, conditional = base.records()
    recipes = [] if generate else json.loads(RECIPES.read_text(encoding='ascii'))
    if not generate:
        assert len(recipes) == len(base.CASES)
    for idx, (key, donor, scale) in enumerate(base.CASES):
        source = conditional[donor]
        row = base.candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        metadata = base.cache_metadata(key, donor, scale, row)
        if compare_export:
            original = base.read_cache(base.cache_file(compare_export, key))
            base.require_cache_metadata(original['metadata'], metadata)
        if generate:
            assert compare_export
            recipes.append(extract(original, row))
        payload = reconstruct(recipes[idx], row, metadata)
        if compare_export:
            assert payload == original
        base.write_cache(base.cache_file(directory, key), payload)
    if generate:
        with RECIPES.open('x', encoding='ascii') as f:
            json.dump(recipes, f, indent=2)
            f.write('\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--compare-export', type=Path)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--joint', action='store_true')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        replay(tmp, args.compare_export, args.generate)
        if args.joint:
            joint(tmp)
