"""Exact arithmetic for the critical-ray exclusion thresholds in CriticalSlit12.
No numerical sampling or assumptions about global coefficient coverage.
"""
from fractions import Fraction as Q
import json


def one(R, d):
    if not 0 < d < R <= 1:
        raise ValueError('Require 0 < d < R <= 1')
    return Q(51, 100)*4*d/(1+d/R)**2


def two(R, d):
    if not 0 < d < R <= 1:
        raise ValueError('Require 0 < d < R <= 1')
    return Q(51, 100)*2*d/(1+(d/R)**2)


def check():
    d = Q(577, 1000)
    assert 3*d*d < 1  # rational Bonk radius is below 1/sqrt(3)
    cases = [('target_one_ray', one(Q(95, 100), d), Q('0.4555'), Q('0.455')),
             ('competitive_one_ray', one(Q(996, 1000), d), Q('0.47191'), Q('0.4719')),
             ('target_two_opposite_rays', two(Q(99, 100), Q(63, 100)), Q('0.4573'), Q('0.455'))]
    for name, lim, witness, target in cases:
        assert lim > witness > target, name
    assert Q('0.471861651863') < Q('0.4719')
    return {name: {'strict_limit_exact': str(lim), 'approx': float(lim),
                   'certified_radius': str(witness), 'excluded_cap': str(target)}
            for name,lim,witness,target in cases}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
