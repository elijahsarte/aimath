"""OpenAI Codex. Common exact phase boxes over ranges of Möbius degrees."""
from fractions import Fraction as Q
from math import comb, lcm, prod

from mobius_five_valent import (cover, phase_norm_square_lower, phase_real_lower,
                                rational_sine_upper, square_root_lower, weight_ratios)


def slope_boxes(p, base):
    """Certify by disjoint sign changes, without assuming interlacing."""
    scale = lcm(*(x.denominator for x in base))
    grid = 1 << 25
    boxes = [()]
    for d in range(1, p):
        coeff = [(-1)**k * comb(d, k) * int(scale * base[k]) * grid**k
                 for k in range(d + 1)]
        # Evaluate scale * grid^d * P_d(x / grid) by integer Horner.
        def evaluate(x):
            acc = coeff[0]
            for c in coeff[1:]:
                acc = acc * x + c
            return acc

        separators = [0, *((lo + hi) // 2 for lo, hi in boxes[-1]), (d+1)*grid]
        zeros = 0
        while coeff[-1 - zeros] == 0:
            zeros += 1
        roots = [(0, 0)] * zeros
        separators = separators[zeros:]
        for a, b in zip(separators, separators[1:]):
            y = evaluate(a)
            assert 0 <= a < b and y * evaluate(b) < 0
            while b - a > 1:
                mid = (a+b)//2
                t = evaluate(mid)
                if t == 0:
                    a = b = mid
                    break
                if y * t < 0:
                    b = mid
                else:
                    a = mid
            assert (a == b and evaluate(a) == 0) or evaluate(a)*evaluate(b) < 0
            roots.append((a, b))
        assert len(roots) == d and all(x[1] < y[0] for x,y in zip(roots[zeros:], roots[zeros+1:]))
        boxes.append(roots)
    return [[(Q(a, grid), Q(b, grid)) for a, b in roots] for roots in boxes]


def simultaneous(p, begin, end):
    """Use extrema across each integer m in the inclusive range."""
    assert 2 <= begin <= end
    params = [(m, rational_sine_upper(p, m) if m > 2*p else None)
              for m in range(begin, end+1)]
    bases = [[Q(comb(m-1, k), (k+1)*(m-1)**k) for k in range(p)] for m, _ in params]
    boxes = [slope_boxes(p, b) for b in bases]
    slopes = [[(min(x[d][i][0] for x in boxes), max(x[d][i][1] for x in boxes))
               for i in range(d)] for d in range(p)]
    major = [comb(p-1, k)*max(b[k] for b in bases) for k in range(p)]
    weights = [*weight_ratios(p, p+1), Q(1)]
    assert min(weights) > 0

    def probe(left, right, low, high):
        upper = sum(c*right**(p-1-k)*high**k for k, c in enumerate(major))
        if upper <= weights[0]:
            return True
        values = [v for m, q in params
                  if (v := phase_real_lower(m, q, left, right, low, high)) is not None]
        if not values:
            return True
        floor = min(values)
        allowance = weights[0]
        for weight, roots in zip(weights[1:], slopes[1:]):
            factors = (phase_norm_square_lower(left, right, low, floor, a, b)
                       for a, b in roots)
            allowance += weight*square_root_lower(prod(factors))
            if allowance >= upper:
                return True
        return False

    return cover(probe, min(4*p, 2*(end-1)))


if __name__ == '__main__':
    for p, split in ((11, 100), (12, 120)):
        total = depth = 0
        cuts = (2, p, 16, 23, 30, 40, 60, split)
        for lo, stop in zip(cuts, cuts[1:]):
            leaves, level = simultaneous(p, lo, stop-1)
            total += leaves
            depth = max(depth, level)
            print(p, lo, stop-1, leaves, level, flush=True)
        print("finite", p, total, depth, flush=True)
