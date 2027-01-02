"""Exact sequential third-row search after the residual-directed best pair."""
import argparse
from fractions import Fraction as Q
import hashlib
import importlib
import json
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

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
CACHE_SCHEMA = 'bloch-exact-pair-record-v1'
DEPENDENCY_MODULES = (
    'angular_threshold', 'bridge_cover', 'hybrid', 'joint18',
    'section_dual_augmented_frontier', 'section_dual_expansion_search',
    'section_dual_residual_guided', 'section_dual_residual_pairs',
    'section_dual_rescale', 'section_dual_coordinate', 'weighted_cover',
    'moving', 'bridges', 'unequal_affine_center', 'conditional_cover56',
    'circular52', 'radius_cover47', 'radius_dual47', 'fast_dual19',
    'conditional_cover56', 'ellipsoid50', 'radial17', 'replay_radius51',
    'radius_cover47',
)
DEPENDENCY_DATA = (
    '.build/projects/BlochsConstant/conditional59_data.json',
    '.build/projects/BlochsConstant/radial_dual17.json',
)


def json_value(value):
    """Encode only exact, deterministic JSON values; reject floats."""
    if type(value) is bool or type(value) is int or type(value) is str or value is None:
        return value
    if type(value) is Q:
        return {'__fraction__': [value.numerator, value.denominator]}
    if isinstance(value, tuple):
        return {'__tuple__': [json_value(item) for item in value]}
    if isinstance(value, dict):
        assert all(type(key) is str for key in value)
        return {key: json_value(value[key]) for key in sorted(value)}
    if isinstance(value, list):
        return [json_value(item) for item in value]
    raise TypeError(f'Non-exact cache value: {type(value).__name__}')


def from_json_value(value):
    if isinstance(value, list):
        return [from_json_value(item) for item in value]
    if isinstance(value, dict):
        if set(value) == {'__fraction__'}:
            numerator, denominator = value['__fraction__']
            return Q(numerator, denominator)
        if set(value) == {'__tuple__'}:
            return tuple(from_json_value(item) for item in value['__tuple__'])
        return {key: from_json_value(item) for key, item in value.items()}
    return value


def canonical_json(value):
    return json.dumps(json_value(value), sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True)


def write_cache(path, payload):
    path = Path(path)
    encoded_payload = canonical_json(payload)
    document = {'payload': payload,
                'sha256': hashlib.sha256(encoded_payload.encode('ascii')).hexdigest()}
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(canonical_json(document) + '\n', encoding='ascii')


def read_cache(path):
    document = from_json_value(json.loads(Path(path).read_text(encoding='ascii')))
    assert set(document) == {'payload', 'sha256'}
    payload = document['payload']
    expected = hashlib.sha256(canonical_json(payload).encode('ascii')).hexdigest()
    assert document['sha256'] == expected, 'Pair cache checksum mismatch'
    return payload


def dependency_fingerprints():
    repo_root = Path(__file__).resolve().parents[2]
    result = []
    for name in sorted(set(DEPENDENCY_MODULES)):
        module = importlib.import_module(name)
        module_path = Path(module.__file__).resolve()
        relative = module_path.relative_to(repo_root).as_posix()
        result.append((name, relative,
                       hashlib.sha256(module_path.read_bytes()).hexdigest()))
    for relative in sorted(DEPENDENCY_DATA):
        path = repo_root / relative
        result.append(('data', relative,
                       hashlib.sha256(path.read_bytes()).hexdigest()))
    return tuple(result)


def require_cache_metadata(actual, expected):
    assert actual == expected, 'Pair cache metadata mismatch'


def cache_metadata(key, donor, scale, source):
    source_hash = hashlib.sha256(canonical_json(source).encode('ascii')).hexdigest()
    code_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    return {
        'schema': CACHE_SCHEMA,
        'endpoint': tuple(map(Q, key)),
        'donor': tuple(map(Q, donor)),
        'scale': Q(scale),
        'source_sha256': source_hash,
        'algorithm_sha256': code_hash,
        'dependencies': dependency_fingerprints(),
        'refine': (16, 4),
        'row_limit': 4,
        'pair_factors': PAIR_FACTORS,
    }


def cache_file(directory, key):
    endpoint = '__'.join(f'{q.numerator}-{q.denominator}' for q in map(Q, key))
    return Path(directory) / f'best-pair-{endpoint}.json'


def validate_cached_pair(record, metadata, source, pair_rows, pair_score):
    assert metadata['schema'] == CACHE_SCHEMA
    assert str(Q(record['t'])) == str(metadata['endpoint'][0])
    assert str(Q(record['v'])) == str(metadata['endpoint'][1])
    assert tuple(map(Q, record['lambda'])) == tuple(map(Q, source['lambda']))
    assert record.get('extra', []) == source.get('extra', [])
    source_ids = {int(index) for index, _ in source['dual']}
    cached_ids = [int(index) for index, _ in record['dual']]
    assert len(cached_ids) == len(set(cached_ids))
    assert set(source_ids) <= set(cached_ids)
    assert set(cached_ids) - source_ids == set(pair_rows)
    assert len(cached_ids) == len(source_ids) + len(pair_rows)
    assert all(Q(weight) >= 0 for _, weight in record['dual'])
    assert type(pair_score) is Q


def self_test_cache():
    metadata = {'schema': CACHE_SCHEMA, 'endpoint': (Q(1, 7), Q(-3, 11))}
    source = {'dual': [[3, '2/5']], 'lambda': [Q(1, 3)], 'extra': []}
    record = {'t': '1/7', 'v': '-3/11', 'dual': [[3, '2/5'], [8, '7/9']],
              'lambda': ['1/3'], 'extra': []}
    validate_cached_pair(record, metadata, source, (8,), Q(5, 13))
    payload = {
        'metadata': metadata,
        'record': record,
        'score': Q(-17, 29),
    }
    expected_metadata = {'source_sha256': 'original',
                         'dependencies': (('hybrid', 'hybrid.py', 'abc'),)}
    require_cache_metadata(expected_metadata, expected_metadata)
    changed_metadata = {'source_sha256': 'original',
                        'dependencies': (('hybrid', 'hybrid.py', 'changed'),)}
    try:
        require_cache_metadata(changed_metadata, expected_metadata)
    except AssertionError:
        pass
    else:
        raise AssertionError('Changed source digest was accepted')
    with TemporaryDirectory(prefix='bloch-pair-cache-') as directory:
        path = Path(directory) / 'record.json'
        write_cache(path, payload)
        first = path.read_bytes()
        assert read_cache(path) == payload
        write_cache(path, payload)
        assert path.read_bytes() == first
        tampered = json.loads(path.read_text(encoding='ascii'))
        tampered['payload']['score'] = json_value(Q(-18, 29))
        path.write_text(json.dumps(tampered), encoding='ascii')
        try:
            read_cache(path)
        except AssertionError as error:
            assert 'checksum' in str(error).lower()
        else:
            raise AssertionError('Tampered cache checksum was accepted')
    print('exact cache round-trip, provenance mismatch and checksum rejection passed')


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


def run(load_pair_cache=None, export_pair_cache=None):
    target, _ = WITNESS
    plain, conditional = records()
    for key, donor, scale in CASES:
        source = conditional[donor]
        base_record = candidate(source, key, scale, tuple(map(Q, source['lambda'])))
        metadata = cache_metadata(key, donor, scale, base_record)
        current = None
        best_pair = None
        pair_info = None
        pair_trials = 0
        cache_status = 'not used'
        if load_pair_cache is not None:
            path = cache_file(load_pair_cache, key)
            payload = read_cache(path)
            require_cache_metadata(payload['metadata'], metadata)
            best_pair = payload['record']
            pair_info = payload['pair_info']
            pair_trials = payload['pair_trials']
            cached_pair_score = payload['pair_score']
            pair_rows = pair_info[:2] if pair_info is not None else ()
            validate_cached_pair(best_pair, metadata, source, pair_rows, cached_pair_score)
            assert replay_score(best_pair, target) == cached_pair_score
            cache_status = f'loaded {path}'
        else:
            current = refine(base_record, target, 16, 4)
        endpoint_bound = reprice(
            key, point_lower52(plain[key], R) if key in plain else Q(-1),
            conditional.get(key), target, STRIP_START)
        if current is not None:
            starting_score = replay_score(current, target)
            assert starting_score < endpoint_bound and starting_score < target
            before_lambda = tuple(map(Q, current['lambda']))
            before_extra = list(current.get('extra', []))

            # Reproduce the exact best two-row search and retain its record.
            ranked = rank_rows(current, key)
            best_pair, best_pair_score, pair_info = current, starting_score, None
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
        else:
            before_lambda = tuple(map(Q, best_pair['lambda']))
            before_extra = list(best_pair.get('extra', []))
            best_pair_score = replay_score(best_pair, target)
        assert best_pair_score < endpoint_bound and best_pair_score < target
        pair_rows = pair_info[:2] if pair_info is not None else ()
        validate_cached_pair(best_pair, metadata, source, pair_rows, best_pair_score)
        if export_pair_cache is not None:
            path = cache_file(export_pair_cache, key)
            write_cache(path, {'metadata': metadata, 'record': best_pair,
                               'pair_info': pair_info, 'pair_trials': pair_trials,
                               'pair_score': best_pair_score})
            cache_status = f'exported {path}'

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
              'pair cache', cache_status,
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
    parser = argparse.ArgumentParser()
    parser.add_argument('--load-pair-cache', type=Path)
    parser.add_argument('--export-pair-cache', type=Path)
    parser.add_argument('--self-test-cache', action='store_true')
    args = parser.parse_args()
    if args.self_test_cache:
        self_test_cache()
    else:
        run(args.load_pair_cache, args.export_pair_cache)
