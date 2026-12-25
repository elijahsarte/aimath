"""Exact minimax regret on a fixed-mass moment fiber, for small grids."""

from fractions import Fraction as Q
from itertools import combinations, product

from moment_envelope import (
    _mode_section, _reduce_balances, _response, _section_support,
    basic_witnesses, certify_missing_grid, check_missing_grid, regret_curve,
)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def equalizer(rows):
    """Probabilities equalizing the selected payoffs, or None if singular."""
    k = len(rows)
    system = [tuple(x-y for x, y in zip(row, rows[0])) + (Q(0),)
              for row in rows[1:]]
    system.append((Q(1),)*(k+1))
    reduced = _reduce_balances(system, range(k))
    if len(reduced) == k and all(row[-1] >= 0 for row in reduced):
        return tuple(row[-1] for row in reduced)


def interaction_rank(matrix):
    """Rank after removing all row and column offsets."""
    base = matrix[0]
    rows = [tuple(Q(x-y) - (row[0]-base[0])
                  for x, y in zip(row[1:], base[1:], strict=True))
            for row in matrix[1:]]
    return len(_reduce_balances(rows, range(len(base)-1)))


def collision_bound(modes, dual, *, upper=False):
    """Pair diameter and regret cap for an optimal attack mixture."""
    sign = 1 if upper else -1
    diameter = Q(0)
    for (_, e, v), (_, f, w) in combinations(dual, 2):
        response = _response(modes, tuple(x-y for x, y in zip(v, w, strict=True)))
        delta = tuple(x-y for x, y in zip(e, f, strict=True))
        diameter = max(diameter, sign*dot(delta, response))
    return diameter, diameter*(1-sum(q*q for q, _, _ in dual))/2


def diameter_deficit(payoff, modes, value, dual, *, upper=False):
    """Split the doubled regret deficit for a certified optimal dual."""
    if not dual or any(q <= 0 for q, _, _ in dual) or sum(
            q for q, _, _ in dual) != 1:
        raise ValueError("need a normalized positive attack support")
    sign = 1 if upper else -1
    diameter, _ = collision_bound(modes, dual, upper=upper)
    uniform = Q(1, len(dual))
    variance = diameter * sum((q-uniform)**2 for q, _, _ in dual)
    responses = [_response(modes, v) for _, _, v in dual]

    def loss(i, j):
        _, error, rival = dual[j]
        delta = tuple(x-y for x, y in zip(rival, dual[i][2], strict=True))
        return sign*(dot(payoff, delta) + dot(error, responses[j])
                     - dot(error, responses[i]))

    pairs = excess = Q(0)
    for i, (p, _, _) in enumerate(dual):
        slack = sum(q*loss(i, j) for j, (q, _, _) in enumerate(dual)) - value
        if slack < 0:
            raise ValueError("dual lower bound fails at an attack rival")
        excess += 2*p*slack
        for j in range(i):
            pairs += 2*p*dual[j][0]*(diameter-loss(i, j)-loss(j, i))
    return variance, pairs, excess


def saddle(matrix, mode_count):
    """Rows maximize, columns minimize. Allow zero basic probabilities."""
    m, n = len(matrix), len(matrix[0])
    limit = min(m, n, mode_count+1, interaction_rank(matrix)+1)
    for k in range(1, limit+1):
        for ii in combinations(range(m), k):
            for jj in combinations(range(n), k):
                block = [tuple(matrix[i][j] for j in jj) for i in ii]
                p = equalizer(block)
                if p is None:
                    continue
                value = dot(block[0], p)
                if any(dot((row[j] for j in jj), p) > value for row in matrix):
                    continue
                q = equalizer(list(zip(*block)))
                if q is not None and all(dot(q, (matrix[i][j] for i in ii)) >= value
                                         for j in range(n)):
                    return value, tuple(zip(jj, p)), tuple(zip(ii, q))
    raise AssertionError("no optimal basis")


def minimax_regret(nodes, data, payoff, result, modes, radius, *, upper=False,
                   balance=None, balances=(), bounds=None, bands=()):
    """Return value, feasible center and (probability, actual error, rival) triples."""
    nodes, payoff = tuple(map(Q, nodes)), tuple(map(Q, payoff))
    data = tuple(None if x is None else Q(x) for x in data)
    r = Q(radius)
    if r < 0 or not data or data[0] is None:
        raise ValueError("need nonnegative radius and fixed mass")
    if not check_missing_grid(nodes, data, result, payoff=payoff) or result[0] is None:
        raise ValueError("need a feasible payoff certificate")
    modes, rows, bounds, n = _mode_section(
        nodes, modes, upper, balance, balances, bounds, bands)
    system = _reduce_balances([tuple(x**k for x in nodes)+(v,)
                               for k, v in enumerate(data) if v is not None],
                              range(len(nodes)))
    vertices = sorted(set(map(tuple, basic_witnesses(
        len(nodes), [row[:-1] for row in system], [row[-1] for row in system]))))
    sign = 1 if upper else -1
    scenarios, matrix = [], []
    center = vertices[0]
    value = Q(-1)
    while True:
        # Separate the proposed center without enumerating the error polytope.
        def attack(v):
            d = tuple(x-y for x, y in zip(v, center))
            support, t = _section_support(_response(modes, d), rows, bounds)
            return sign*dot(payoff, d) + r*support, tuple(sign*r*x for x in t[:n]), v

        worst, error, rival = max(map(attack, vertices))
        if worst <= value:
            return value, center, tuple((q, *scenarios[i]) for i, q in dual if q)
        scenarios.append((error, rival))
        f = tuple(a + sum(e*row[j] for e, row in zip(error, modes))
                  for j, a in enumerate(payoff))
        matrix.append(tuple(sign*(dot(f, rival)-dot(f, v)) for v in vertices))
        value, primal, dual = saddle(matrix, n)
        center = tuple(sum(p*vertices[j][i] for j, p in primal) for i in range(len(nodes)))


def verify():
    nodes = (-1, 0, 1)
    modes = ((1, 0, -1), (0, 2, 1))
    sections = [
        ({}, list(product((-1, 1), repeat=2))),
        (dict(balance=(1, -2)), [(-1, Q(-1, 2)), (1, Q(1, 2))]),
        (dict(bounds=((-2, 1), (0, 2)), bands=[((1, 1), 0, 1)]),
         [(-2, 2), (-1, 2), (0, 0), (1, 0)])]
    for data, vertices in [
            ((1, None, None), [(1, 0, 0), (0, 1, 0), (0, 0, 1)]),
            ((1, 0, None), [(Q(1, 2), 0, Q(1, 2)), (0, 1, 0)]),
            ((0, 0, 0), [(0, 0, 0)])]:
        for f, upper, (options, corners) in product(
                [(0, 0, 0), (2, 1, -1)], (False, True), sections):
            cert = certify_missing_grid(nodes, data, payoff=f)
            curve = regret_curve(nodes, data, f, cert, modes, upper=upper, **options)
            for r in (0, Q(1, 3), 3):
                value, u, dual = minimax_regret(
                    nodes, data, f, cert, modes, r, upper=upper, **options)
                assert min(u) >= 0 and all(
                    b is None or dot(u, [x**k for x in nodes]) == b
                    for k, b in enumerate(data))
                assert 0 <= value <= max(s*r-c for _, s, c, *_ in curve)

                def loss(w, e, v):
                    g = [a+e[0]*b+e[1]*c for a, b, c in zip(f, *modes)]
                    return (1 if upper else -1)*(dot(g, v)-dot(g, w))

                errors = [(r*a, r*b) for a, b in corners]
                assert max(loss(u, e, v) for e in errors for v in vertices) == value
                assert sum(q for q, _, _ in dual) == 1
                diameter, cap = collision_bound(modes, dual, upper=upper)
                terms = diameter_deficit(f, modes, value, dual, upper=upper)
                assert min(terms) >= 0
                assert sum(terms) == diameter*(1-Q(1, len(dual))) - 2*value
                assert value <= cap <= diameter*Q(len(dual)-1, 2*len(dual))
                table = [[loss(w, e, v) for w in vertices] for _, e, v in dual]
                assert len(dual) <= interaction_rank(table)+1
                for q, e, v in dual:
                    assert q > 0 and v in vertices and loss(u, e, v) == value
                    a, b = e
                    if "balance" in options:
                        assert a == 2*b and abs(a) <= r
                    elif "bands" in options:
                        assert -2*r <= a <= r and 0 <= b <= 2*r and 0 <= a+b <= r
                    else:
                        assert max(map(abs, e)) <= r
                assert min(sum(q*loss(w, e, v) for q, e, v in dual)
                           for w in vertices) == value
    f = (0, 0, 0)
    data = (1, None, None)
    cert = certify_missing_grid(nodes, data, payoff=f)
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    value, u, dual = minimax_regret(nodes, data, f, cert, identity, 1)
    assert value == Q(4, 3) and u == (Q(1, 3),)*3 and len(dual) == 3
    assert collision_bound(identity, dual) == (4, value)
    assert interaction_rank([[1, 4, 2], [3, 6, 4]]) == 0
    for size in range(2, 6):
        grid = tuple(range(size))
        zero = (0,)*size
        obs = (1,) + (None,)*(size-1)
        basis = tuple(tuple(int(i == j) for j in grid) for i in grid)
        cert = certify_missing_grid(grid, obs, payoff=zero)
        for upper in (False, True):
            value, center, dual = minimax_regret(
                grid, obs, zero, cert, basis, Q(3, 2), upper=upper)
            assert center == (Q(1, size),)*size and len(dual) == size
            assert value == 3*Q(size-1, size)
            assert collision_bound(basis, dual, upper=upper) == (6, value)
            assert diameter_deficit(zero, basis, value, dual, upper=upper) == (0, 0, 0)
    print("108 minimax certificates and sharp collision bounds through size 5 verified")


if __name__ == "__main__":
    verify()
