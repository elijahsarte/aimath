"""OpenAI Codex. Numerical search hints, followed by independent exact replay."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
from subprocess import run
from tempfile import TemporaryDirectory

from section_dual_pair_recipe import base, replay
from radius_dual47 import D, selected_row, primitive_tail, powers
from ellipsoid50 import boxes


def proposal(row, key, executable, rho, rounds):
    atoms, _ = base.j.triple(*key)
    extra = row.get('extra', [])
    active = {int(i): Q(w) for i, w in row['dual']}
    tags = {}
    for i in list(active)+list(range(426+len(extra))):
        tag = selected_row(i, atoms, extra)
        if tag[0] == 'sample':
            tags.setdefault(tag, i)
    residual = base.residual(dict(row, dual=[], **{"lambda": ["0"]*3}))
    data = [f'{len(tags)+3} {len(residual)} {rounds} {rho}']
    for (x, y), bound in zip(residual, boxes(), strict=True):
        data.append(f'{x/D} {y/D} {float(bound)}')
    for i in tags.values():
        feature, cost = base.row_feature(i, atoms, extra)
        data.append(f'{float(active.get(i, 0))} {float(cost)}')
        data.extend(f'{x/D} {y/D}' for x, y in feature)
    for atom, lam in zip(atoms, row['lambda']):
        data.append(f'{float(Q(lam))} {float(base.R-base.WITNESS[0]+primitive_tail(base.R))}')
        for k, (x, y) in enumerate(powers(base.j.scale(atom, base.R)), 2):
            factor = -base.R/(k+1) if k % 2 == 0 else Q(0)
            data.append(f'{float(x*factor/D)} {float(y*factor/D)}')
    output = run([executable], input='\n'.join(data), text=True, capture_output=True, check=True)
    weights = list(map(int, output.stdout.split()))
    assert len(weights) == len(tags)+3 and min(weights) >= 0
    return ([[i, str(Q(w, 10**18))] for i, w in zip(tags.values(), weights) if w],
            [str(Q(w, 10**18)) for w in weights[-3:]])


def check(row, dual, target, initial, price, lam=None):
    ids = [i for i, _ in dual]
    assert len(ids) == len(set(ids)) and all(Q(w) > 0 for _, w in dual)
    trial = dict(row, dual=dual)
    if lam is not None:
        assert len(lam) == 3 and all(Q(w) >= 0 for w in lam)
        trial['lambda'] = lam
    score = base.replay_score(trial, target)
    absent = set(ids)-set(dict(row['dual']))
    print('count', len(ids), 'new', len(absent), 'floor x 10^20 score, gain, price gap, target gap',
          [v//Q(1, 10**20) for v in (score, score-initial, price-score, target-score)], flush=True)
    return score


FILE = Path(__file__).with_suffix('.json')


def search(tmp, output=None):
    exe = str(Path(tmp)/'hint')
    if output is not None:
        run(['g++', '-O3', '-std=c++17', str(Path(__file__).with_name('section_dual_joint_hint.cpp')),
             '-o', exe], check=True)
        witnesses = []
    else:
        witnesses = json.loads(FILE.read_text())
        assert len(witnesses) == len(base.CASES)
    replay(tmp)
    target, _ = base.WITNESS
    plain, conditional = base.records()
    for idx, (key, donor, scale) in enumerate(base.CASES):
        payload = base.read_cache(base.cache_file(tmp, key))
        row = payload['record']
        initial = base.replay_score(row, target)
        assert initial == payload['pair_score']
        price = base.reprice(key, base.point_lower52(plain[key], base.R)
                             if key in plain else Q(-1), conditional.get(key),
                             target, base.STRIP_START)
        print('endpoint', tuple(map(str, key)), 'without coefficient rows', flush=True)
        stripped = [[i, w] for i, w in row['dual'] if not 414 <= i < 426]
        stripped_score = check(row, stripped, target, initial, price)
        assert stripped_score > initial
        if output is not None:
            rho = (0.86, 0.90)[idx]
            dual, lam = proposal(row, key, exe, rho, 450)
            def fixed(w):
                z = Q(w)*10**18
                assert z.denominator == 1
                return int(z)
            witnesses.append(dict(key=list(map(str, key)), rows=[[i, fixed(w)] for i, w in dual],
                                  multipliers=list(map(fixed, lam))))
        data = witnesses[idx]
        assert data['key'] == list(map(str, key))
        assert all(type(i) is int and type(w) is int and (0 <= i < 414 or
                   426 <= i < 426+len(row['extra'])) for i, w in data['rows'])
        assert all(type(w) is int for w in data['multipliers'])
        dual = [[i, str(Q(w, 10**18))] for i, w in data['rows']]
        lam = [str(Q(w, 10**18)) for w in data['multipliers']]
        score = check(row, dual, target, initial, price, lam)
        assert score > stripped_score
        if output is None:
            assert score - initial > (Q('6.75e-7'), Q('8.31e-7'))[idx]
            assert 0 < price-score < target-score < Q('1e-7')
        if output is not None:
            data['score_floor_20'] = score // Q(1, 10**20)
        assert score // Q(1, 10**20) == data['score_floor_20']
    if output is not None:
        with output.open('x') as f:
            json.dump(witnesses, f, separators=(',', ':'))
            f.write('\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--generate', type=Path, help='write a new numerical proposal to an unused path')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        search(tmp, args.generate)
