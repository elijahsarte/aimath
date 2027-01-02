"""Uniform radial scale with any feasible prefix of normalized errors."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from conditional_scale import range_scale, uniform_scale
from moment_envelope import recover_weights, power_witnesses


def conditional(witness, prefix):
    indices, weights = witness
    roots = tuple(i*i for i in indices)
    p = len(weights)
    outside = tuple(i*i for i in range(1, p+1) if i not in indices)
    row = tuple(map(Q, prefix))
    k = len(row)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(weights) < 0 or
            any(w and i not in indices for i, w in enumerate(weights, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1):
        raise ValueError("invalid witness or prefix")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()
    for a in roots:
        row = (row[0],)+tuple(y-a*x for x, y in zip(row, row[1:]))
    laws = []
    for nodes in combinations(outside, k):
        law = recover_weights(nodes, row)
        if min(law) >= 0:
            laws.append((nodes, law))
    if not laws:
        raise ValueError("infeasible error prefix")
    bounds = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        for nodes, law in laws:
            # The interpolation remainder is a scalar times prod(x-node)/(x-a).
            factor = Q(sign, derivative*prod(a-b for b in nodes))
            if any(factor*prod(x-b for b in nodes)/(x-a) > 0 for x in outside):
                continue
            load = sum(w*Q(sign, derivative*(x-a)) for x, w in zip(nodes, law))
            if load > 0:
                bounds.append((Q(weights[i-1])/load, i, tuple(zip(nodes, law))))
            break
        else:
            raise AssertionError("missing upper supporting facet")
    return min(bounds)


def _shift_prefix(roots, row):
    """Apply the finite-difference shifts for a tuple of root nodes."""
    row = tuple(map(Q, row))
    for a in roots:
        row = (row[0],) + tuple(y-a*x for x, y in zip(row, row[1:]))
    return row


def _matrix_rank(rows):
    """Exact row rank over the rational field."""
    rows = [list(map(Q, row)) for row in rows]
    if not rows:
        return 0
    m, n = len(rows), len(rows[0])
    rank = 0
    for col in range(n):
        pivot = next((i for i in range(rank, m) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        value = rows[rank][col]
        rows[rank] = [entry/value for entry in rows[rank]]
        for i in range(m):
            if i != rank and rows[i][col] != 0:
                factor = rows[i][col]
                rows[i] = [a-factor*b for a, b in zip(rows[i], rows[rank])]
        rank += 1
        if rank == m:
            break
    return rank


def interval_conditional(witness, prefix, next_low, next_high):
    """Sharp common scale with a prefix fixed and the next error in an interval.

    The prefix contains normalized errors starting with one.  The next raw
    normalized error ranges over [next_low, next_high].  After filtering by
    the facet roots this fixes moments 0 through k-1 and puts moment k in
    an interval.  Return scale, limiting root, maximizing raw next error,
    its contact law and per-root maximizing envelope data.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    low, high = Q(next_low), Q(next_high)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or low > high):
        raise ValueError("invalid witness, prefix or next-error interval")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    # The last filtered entry is affine in the next raw error with slope one.
    row0 = _shift_prefix(roots, row+(Q(0),))
    row1 = _shift_prefix(roots, row+(Q(1),))
    base = row0[-1]
    if row1[-1]-base != 1:
        raise AssertionError("next filtered moment did not shift by one")
    fixed = row0[:-1]
    lo, hi = low+base, high+base

    candidates = []

    def add(nodes, law, t):
        if min(law, default=0) >= 0:
            candidates.append((tuple(map(Q, nodes)), tuple(map(Q, law)), Q(t)))

    if k == len(outside):
        law = recover_weights(outside, fixed)
        t = sum(w*x**k for x, w in zip(outside, law))
        if min(law) >= 0 and lo <= t <= hi:
            add(outside, law, t)
    else:
        # Extreme points with the next-moment bound inactive have k nodes.
        for nodes in combinations(outside, k):
            law = recover_weights(nodes, fixed)
            t = sum(w*x**k for x, w in zip(nodes, law))
            if min(law) >= 0 and lo <= t <= hi:
                add(nodes, law, t)
        # Active next-moment bound leaves k+1 nodes and an affine family.
        for nodes in combinations(outside, k+1):
            w0 = recover_weights(nodes, fixed+(Q(0),))
            w1 = recover_weights(nodes, fixed+(Q(1),))
            left, right = lo, hi
            feasible = True
            for a, b in zip(w0, w1):
                slope = b-a
                if slope > 0:
                    left = max(left, -a/slope)
                elif slope < 0:
                    right = min(right, -a/slope)
                elif a < 0:
                    feasible = False
            if feasible and left <= right:
                for t in ({left, right}):
                    law = tuple(a+t*(b-a) for a, b in zip(w0, w1))
                    add(nodes, law, t)

    if not candidates:
        raise ValueError("no feasible next moment in the interval")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t, tuple(zip(nodes, law))
        load, t, law = best
        envelopes[i] = load, t-base, law
        if load > 0:
            limits.append((v[i-1]/load, i, t-base, law))
    if not limits:
        raise ValueError("no positive load on the interval")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def _clip_polygon(poly, a, b, c):
    """Clip a rational polygon by the half-plane a + b*x + c*y >= 0."""
    if not poly:
        return []
    out = []
    n = len(poly)
    for j in range(n):
        p = poly[j]
        q = poly[(j+1) % n]
        vp = a+b*p[0]+c*p[1]
        vq = a+b*q[0]+c*q[1]
        inp = vp >= 0
        inq = vq >= 0
        if inp and inq:
            out.append(q)
        elif inp != inq:
            t = vp/(vp-vq)
            cross = (p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1]))
            if inp:
                out.append(cross)
            else:
                out.append(cross)
                out.append(q)
    result = []
    for point in out:
        if not result or result[-1] != point:
            result.append(point)
    if len(result) > 1 and result[0] == result[-1]:
        result.pop()
    return result


def _det3(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
            - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
            + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))


def _solve3(A, b):
    """Solve a rational 3x3 linear system, or return None when singular."""
    d = _det3(A)
    if d == 0:
        return None
    out = []
    for col in range(3):
        m = [list(row) for row in A]
        for r in range(3):
            m[r][col] = b[r]
        out.append(_det3(m)/d)
    return tuple(out)


def _polytope3_vertices(ineq):
    """Vertices of a bounded 3-polytope given a+b*x+c*y+d*z >= 0."""
    for a, b, c, d in ineq:
        if b == 0 and c == 0 and d == 0 and a < 0:
            return []
    planes = [(a, b, c, d) for a, b, c, d in ineq if (b, c, d) != (0, 0, 0)]
    out = set()
    for i in range(len(planes)):
        for j in range(i+1, len(planes)):
            for k in range(j+1, len(planes)):
                A = [[planes[t][r] for r in (1, 2, 3)]
                     for t in (i, j, k)]
                b = [-planes[t][0] for t in (i, j, k)]
                p = _solve3(A, b)
                if p is None:
                    continue
                if all(a+b*x+c*y+d*z >= 0
                       for a, b, c, d in ineq
                       for x, y, z in (p,)):
                    out.add(p)
    return sorted(out)


def _solve_linear(A, b):
    """Solve a rational n x n system for n <= 3, or return None."""
    n = len(A)
    if n == 0:
        return ()
    M = [list(row)+[b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if M[r][col] != 0), None)
        if pivot is None:
            return None
        M[col], M[pivot] = M[pivot], M[col]
        pv = M[col][col]
        M[col] = [v/pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c]-f*M[col][c] for c in range(n+1)]
    return tuple(M[i][n] for i in range(n))


def _polytope_vertices(ineq, dim):
    """Vertices of a bounded rational polytope in dimension 0, 1, 2 or 3."""
    norm = []
    for row in ineq:
        if len(row) != dim+1:
            raise ValueError("bad polytope inequality")
        row = tuple(map(Q, row))
        if all(c == 0 for c in row[1:]):
            if row[0] < 0:
                return []
        else:
            norm.append(row)
    if dim == 0:
        return [()]
    out = set()
    for chosen in combinations(norm, dim):
        A = [list(row[1:]) for row in chosen]
        b = [-row[0] for row in chosen]
        p = _solve_linear(A, b)
        if p is None:
            continue
        if all(row[0]+sum(c*x for c, x in zip(row[1:], p)) >= 0
               for row in norm):
            out.add(p)
    return sorted(out)


def cube_conditional(witness, prefix, low0, high0, low1, high1,
                     low2, high2):
    """Sharp common scale when the next three raw errors vary in a box.

    The fixed prefix is followed by three independently varying raw
    normalized errors.  Extreme laws have at most k+3 support nodes.
    The k+3 support polygon is the intersection of a cube with affine
    nonnegativity half-planes; its vertices are enumerated exactly.
    Return scale, limiting root, maximizing raw triple, contact law,
    and per-root envelope data.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    l0, h0, l1, h1, l2, h2 = map(Q, (low0, high0, low1, high1, low2, high2))
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or
            l0 > h0 or l1 > h1 or l2 > h2):
        raise ValueError("invalid witness, prefix or three-moment box")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    row0 = _shift_prefix(roots, row+(Q(0), Q(0), Q(0)))
    base = row0[k:k+3]
    basis = []
    for j in range(3):
        extra = [Q(0), Q(0), Q(0)]
        extra[j] = Q(1)
        r = _shift_prefix(roots, row+tuple(extra))
        basis.append(tuple(r[k+i]-base[i] for i in range(3)))
    A = tuple(tuple(basis[j][i] for j in range(3)) for i in range(3))
    if A[0][0] != 1 or A[0][1] != 0 or A[0][2] != 0 or A[1][2] != 0:
        raise AssertionError("unexpected raw-to-filtered moment map")
    fixed = row0[:k]

    candidates = []

    def add(nodes, law, t):
        if min(law, default=0) >= 0:
            candidates.append((tuple(map(Q, nodes)), tuple(map(Q, law)),
                               tuple(map(Q, t))))

    def moments(nodes, law):
        return tuple(sum(w*x**(k+r) for x, w in zip(nodes, law))
                     for r in range(3))

    def raw_from_moments(m):
        return _solve3(A, tuple(m[r]-base[r] for r in range(3)))

    def restricted(interval, const, coef):
        left, right = interval
        if coef > 0:
            left = max(left, -const/coef)
        elif coef < 0:
            right = min(right, -const/coef)
        elif const < 0:
            return None
        return (left, right) if left <= right else None

    for size in range(k, min(k+3, len(outside))+1):
        for nodes in combinations(outside, size):
            if size == k:
                law = recover_weights(nodes, fixed)
                if min(law, default=0) >= 0:
                    t = raw_from_moments(moments(nodes, law))
                    if (t is not None and l0 <= t[0] <= h0 and
                            l1 <= t[1] <= h1 and l2 <= t[2] <= h2):
                        add(nodes, law, t)
            elif size == k+1:
                w0 = recover_weights(nodes, fixed+(base[0],))
                w1 = recover_weights(nodes, fixed+(base[0]+1,))
                dw = tuple(b-a for a, b in zip(w0, w1))
                t0_data = raw_from_moments(moments(nodes, w0))
                t1_data = raw_from_moments(moments(nodes, w1))
                if t0_data is None or t1_data is None:
                    continue
                d1 = t1_data[1]-t0_data[1]
                d2 = t1_data[2]-t0_data[2]
                interval = (l0, h0)
                for const, coef in zip(w0, dw):
                    interval = restricted(interval, const, coef)
                    if interval is None:
                        break
                if interval is not None:
                    interval = restricted(interval, t0_data[1]-l1, d1)
                if interval is not None:
                    interval = restricted(interval, h1-t0_data[1], -d1)
                if interval is not None:
                    interval = restricted(interval, t0_data[2]-l2, d2)
                if interval is not None:
                    interval = restricted(interval, h2-t0_data[2], -d2)
                if interval is not None:
                    for t0 in {interval[0], interval[1]}:
                        law = tuple(a+t0*b for a, b in zip(w0, dw))
                        t = raw_from_moments(moments(nodes, law))
                        assert t is not None and t[0] == t0
                        add(nodes, law, t)
            elif size == k+2:
                data00 = fixed+(base[0], base[1])
                data10 = fixed+(base[0]+A[0][0], base[1]+A[1][0])
                data01 = fixed+(base[0]+A[0][1], base[1]+A[1][1])
                w00 = recover_weights(nodes, data00)
                w10 = recover_weights(nodes, data10)
                w01 = recover_weights(nodes, data01)
                dw0 = tuple(b-a for a, b in zip(w00, w10))
                dw1 = tuple(b-a for a, b in zip(w00, w01))
                m2_0 = sum(a*x**(k+2) for a, x in zip(w00, nodes))
                m2_0_x = sum(a*x**(k+2) for a, x in zip(dw0, nodes))
                m2_0_y = sum(a*x**(k+2) for a, x in zip(dw1, nodes))
                t2_const = (m2_0-base[2]-A[2][0]*0-A[2][1]*0)/A[2][2]
                t2_x = (m2_0_x-A[2][0])/A[2][2]
                t2_y = (m2_0_y-A[2][1])/A[2][2]
                poly = [(l0, l1), (h0, l1), (h0, h1), (l0, h1)]
                for a, b, c in zip(w00, dw0, dw1):
                    poly = _clip_polygon(poly, a, b, c)
                    if not poly:
                        break
                if poly:
                    poly = _clip_polygon(poly, t2_const-l2, t2_x, t2_y)
                if poly:
                    poly = _clip_polygon(poly, h2-t2_const, -t2_x, -t2_y)
                for t0, t1 in poly:
                    law = tuple(a+b*t0+c*t1
                                for a, b, c in zip(w00, dw0, dw1))
                    m = moments(nodes, law)
                    t = raw_from_moments(m)
                    assert t is not None
                    add(nodes, law, t)
            else:
                col = [(A[0][j], A[1][j], A[2][j]) for j in range(3)]
                data0 = fixed+(base[0], base[1], base[2])
                data1 = fixed+tuple(base[r]+A[r][0] for r in range(3))
                data2 = fixed+tuple(base[r]+A[r][1] for r in range(3))
                data3 = fixed+tuple(base[r]+A[r][2] for r in range(3))
                w0 = recover_weights(nodes, data0)
                w1 = recover_weights(nodes, data1)
                w2 = recover_weights(nodes, data2)
                w3 = recover_weights(nodes, data3)
                d0 = tuple(b-a for a, b in zip(w0, w1))
                d1 = tuple(b-a for a, b in zip(w0, w2))
                d2 = tuple(b-a for a, b in zip(w0, w3))
                ineq = [(-l0, Q(1), Q(0), Q(0)), (h0, Q(-1), Q(0), Q(0)),
                        (-l1, Q(0), Q(1), Q(0)), (h1, Q(0), Q(-1), Q(0)),
                        (-l2, Q(0), Q(0), Q(1)), (h2, Q(0), Q(0), Q(-1))]
                ineq += [(a, b, c, d) for a, b, c, d in zip(w0, d0, d1, d2)]
                for t0, t1, t2 in _polytope3_vertices(ineq):
                    law = tuple(a+b*t0+c*t1+d*t2
                                for a, b, c, d in zip(w0, d0, d1, d2))
                    add(nodes, law, (t0, t1, t2))

    if not candidates:
        raise ValueError("no feasible three-moment triple in the box")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t, tuple(zip(nodes, law))
        load, t, law = best
        envelopes[i] = load, t, law
        if load > 0:
            limits.append((v[i-1]/load, i, t, law))
    if not limits:
        raise ValueError("no positive load in the three-moment box")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def polytope3_conditional(witness, prefix, ineq):
    """Sharp common scale when the next three raw errors lie in a polytope.

    Each constraint is a rational tuple (a,b,c,d) meaning
    a+b*t0+c*t1+d*t2 >= 0.  The caller supplies a nonempty bounded
    polytope.  Every extreme feasible law has at most k+3 support nodes;
    on each support the weights and raw moments are affine functions of
    the first size-k raw coordinates.  Exact vertex enumeration over the
    nonnegativity and polytope inequalities therefore finds every load
    maximum.  Return scale, limiting root, maximizing raw triple,
    contact law, and per-root envelope data.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    poly = tuple(tuple(map(Q, item)) for item in ineq)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or
            not poly or any(len(item) != 4 for item in poly)):
        raise ValueError("invalid witness, prefix or three-moment polytope")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    row0 = _shift_prefix(roots, row+(Q(0), Q(0), Q(0)))
    base = row0[k:k+3]
    basis = []
    for j in range(3):
        extra = [Q(0), Q(0), Q(0)]
        extra[j] = Q(1)
        r = _shift_prefix(roots, row+tuple(extra))
        basis.append(tuple(r[k+i]-base[i] for i in range(3)))
    A = tuple(tuple(basis[j][i] for j in range(3)) for i in range(3))
    if A[0][0] != 1 or A[0][1] != 0 or A[0][2] != 0 or A[1][2] != 0:
        raise AssertionError("unexpected raw-to-filtered moment map")
    fixed = row0[:k]

    candidates = []

    def moments(nodes, law):
        return tuple(sum(w*x**(k+r) for x, w in zip(nodes, law))
                     for r in range(3))

    def raw_from_moments(m):
        return _solve3(A, tuple(m[r]-base[r] for r in range(3)))

    for size in range(k, min(k+3, len(outside))+1):
        d = size-k
        for nodes in combinations(outside, size):
            def data_at(u):
                return fixed + tuple(base[r]+
                    sum(A[r][j]*u[j] for j in range(d)) for r in range(d))
            w0 = recover_weights(nodes, data_at((Q(0),)*d))
            t0 = raw_from_moments(moments(nodes, w0))
            dws = []
            dts = []
            for j in range(d):
                u = [Q(0)]*d
                u[j] = Q(1)
                wj = recover_weights(nodes, data_at(u))
                dws.append(tuple(b-a for a, b in zip(w0, wj)))
                tj = raw_from_moments(moments(nodes, wj))
                dts.append(tuple(tj[r]-t0[r] for r in range(3)))
            constraints = [(w0[i],)+tuple(dws[j][i] for j in range(d))
                           for i in range(size)]
            for a, b, c, e in poly:
                constraints.append(
                    (a+b*t0[0]+c*t0[1]+e*t0[2],)+
                    tuple(b*dts[j][0]+c*dts[j][1]+e*dts[j][2]
                          for j in range(d)))
            for u in _polytope_vertices(constraints, d):
                law = tuple(w0[i]+sum(u[j]*dws[j][i] for j in range(d))
                            for i in range(size))
                t = tuple(t0[r]+sum(u[j]*dts[j][r] for j in range(d))
                          for r in range(3))
                if min(law, default=0) < 0:
                    raise AssertionError("negative vertex weight")
                if any(a+b*t[0]+c*t[1]+e*t[2] < 0
                       for a, b, c, e in poly):
                    raise AssertionError("vertex outside polytope")
                if raw_from_moments(moments(nodes, law)) != t:
                    raise AssertionError("inconsistent vertex moments")
                candidates.append((tuple(map(Q, nodes)), law, t))

    if not candidates:
        raise ValueError("no feasible three-moment triple in the polytope")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t, tuple(zip(nodes, law))
        load, t, law = best
        envelopes[i] = load, t, law
        if load > 0:
            limits.append((v[i-1]/load, i, t, law))
    if not limits:
        raise ValueError("no positive load in the three-moment polytope")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def polytope_conditional(witness, prefix, ineq):
    """Sharp common scale when any number of next raw errors lie in a polytope.

    Constraints are tuples (a,b0,...,b_{r-1}) for
    a + b0*t0 + ... + b_{r-1}*t_{r-1} >= 0.  The dimension r is inferred
    from the constraint length.  Extreme laws use at most k+r support
    nodes, so exact vertex enumeration over all supports and affine
    parameter polytopes gives the sharp common scale and contact laws.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    if not ineq or any(len(item) < 2 for item in ineq):
        raise ValueError("invalid polytope constraints")
    r = len(ineq[0])-1
    poly = tuple(tuple(map(Q, item)) for item in ineq)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or r < 1 or
            any(len(item) != r+1 for item in poly)):
        raise ValueError("invalid witness, prefix or polytope")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    zeros = (Q(0),)*r
    row0 = _shift_prefix(roots, row+zeros)
    base = row0[k:k+r]
    responses = []
    for i in range(r):
        extra = [Q(0)]*r
        extra[i] = Q(1)
        shifted = _shift_prefix(roots, row+tuple(extra))
        responses.append([shifted[k+j]-base[j] for j in range(r)])
    A = [[responses[i][j] for i in range(r)] for j in range(r)]
    if any(A[i][j] != 0 for i in range(r) for j in range(i+1, r)):
        raise AssertionError("moment map is not triangular")
    if any(A[i][i] != 1 for i in range(r)):
        raise AssertionError("moment map diagonal is not one")
    fixed = row0[:k]

    candidates = []

    def moments(nodes, law):
        return tuple(sum(w*x**(k+j) for x, w in zip(nodes, law))
                     for j in range(r))

    def raw_from_moments(m):
        return _solve_linear(A, tuple(m[j]-base[j] for j in range(r)))

    for size in range(k, min(k+r, len(outside))+1):
        d = size-k
        for nodes in combinations(outside, size):
            def data_at(u):
                return fixed + tuple(base[j]+
                    sum(A[j][i]*u[i] for i in range(d)) for j in range(d))
            w0 = recover_weights(nodes, data_at((Q(0),)*d))
            t0 = raw_from_moments(moments(nodes, w0))
            if t0 is None:
                raise AssertionError("singular raw moment map")
            dws = []
            dts = []
            for j in range(d):
                u = [Q(0)]*d
                u[j] = Q(1)
                wj = recover_weights(nodes, data_at(u))
                dws.append(tuple(b-a for a, b in zip(w0, wj)))
                tj = raw_from_moments(moments(nodes, wj))
                if tj is None:
                    raise AssertionError("singular raw moment map")
                dts.append(tuple(tj[q]-t0[q] for q in range(r)))
            constraints = [(w0[i],)+tuple(dws[j][i] for j in range(d))
                           for i in range(size)]
            for item in poly:
                a = item[0]
                coeff = item[1:]
                constraints.append(
                    (a+sum(coeff[q]*t0[q] for q in range(r)),)+
                    tuple(sum(coeff[q]*dts[j][q] for q in range(r))
                          for j in range(d)))
            for u in _polytope_vertices(constraints, d):
                law = tuple(w0[i]+sum(u[j]*dws[j][i] for j in range(d))
                            for i in range(size))
                t = tuple(t0[q]+sum(u[j]*dts[j][q] for j in range(d))
                          for q in range(r))
                if min(law, default=0) < 0:
                    raise AssertionError("negative vertex weight")
                if any(item[0]+sum(item[q+1]*t[q] for q in range(r)) < 0
                       for item in poly):
                    raise AssertionError("vertex outside polytope")
                check = raw_from_moments(moments(nodes, law))
                if check is None or check != t:
                    raise AssertionError("inconsistent vertex moments")
                candidates.append((tuple(map(Q, nodes)), law, t))

    if not candidates:
        raise ValueError("no feasible raw triple in the polytope")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t, tuple(zip(nodes, law))
        load, t, law = best
        envelopes[i] = load, t, law
        if load > 0:
            limits.append((v[i-1]/load, i, t, law))
    if not limits:
        raise ValueError("no positive load in the polytope")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def polytope_dual_certificate(witness, prefix, ineq, root=None):
    """Return an exact dual certificate for one root envelope.

    By default certifies the limiting root; `root` selects any root
    index present in the envelope map.  Returns (y, active, lam, bound),
    where y gives a degree-at-most-k-1 polynomial part, active lists the
    active polytope inequalities, lam >= 0 are their multipliers, and
    the pointwise inequality

        y(x) - sum_j lam_j * g_j(x) >= cost(x)

    holds at every outside grid node.  The right side has fixed
    expectation `bound`, hence it certifies the primal root load.
    """
    limit, idx, peak, law, envelopes = polytope_conditional(
        witness, prefix, ineq)
    if root is not None:
        if root not in envelopes:
            raise ValueError("unknown root in envelope map")
        idx = root
        _, peak, law = envelopes[root]
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    r = len(ineq[0])-1
    poly = tuple(tuple(map(Q, item)) for item in ineq)
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()
    zeros = (Q(0),)*r
    row0 = _shift_prefix(roots, row+zeros)
    base = row0[k:k+r]
    responses = []
    for j in range(r):
        extra = [Q(0)]*r
        extra[j] = Q(1)
        shifted = _shift_prefix(roots, row+tuple(extra))
        responses.append([shifted[k+i]-base[i] for i in range(r)])
    A = [[responses[j][i] for j in range(r)] for i in range(r)]

    def raw_vec(x):
        moments = [Q(x)**(k+q) for q in range(r)]
        return _solve_linear(A, [moments[q]-base[q] for q in range(r)])

    def g_at(j, x):
        item = poly[j]
        phi = raw_vec(x)
        return item[0]+sum(item[q+1]*phi[q] for q in range(r))

    root_value = idx*idx
    derivative = prod(root_value-b for b in roots if b != root_value)
    cost = lambda x: Q(sign, (x-root_value)*derivative)
    support = [(Q(x), w) for x, w in law if w > 0]
    d = len(support)-k
    active = [j for j in range(len(poly))
              if poly[j][0]+sum(poly[j][q+1]*peak[q]
                                for q in range(r)) == 0]
    fixed = row0[:k]
    for chosen in combinations(active, d):
        rows = []
        rhs = []
        for x, _ in support:
            rows.append([x**j for j in range(k)] +
                        [-g_at(j, x) for j in chosen])
            rhs.append(cost(x))
        sol = _solve_linear(rows, rhs)
        if sol is None:
            continue
        y = sol[:k]
        lam = sol[k:]
        if any(t < 0 for t in lam):
            continue
        if any(sum(y[j]*Q(x)**j for j in range(k)) -
               sum(lam[z]*g_at(j, x) for z, j in enumerate(chosen)) <
               cost(x) for x in outside):
            continue
        bound = sum(y[j]*fixed[j] for j in range(k))
        load = sum(w*cost(x) for x, w in support)
        if bound == load:
            return tuple(y), tuple(chosen), tuple(lam), bound
    raise ValueError("no nonnegative dual certificate found")


def polytope_dual_slack(witness, prefix, ineq, root=None):
    """Return exact dual-majorant gaps at every outside grid node.

    The returned tuple contains (x, poly(x)-cost(x)) after subtracting
    the nonnegative constraint combination.  These gaps certify
    complementary slackness: positive-weight support nodes have gap 0.
    """
    y, chosen, lam, bound = polytope_dual_certificate(
        witness, prefix, ineq, root)
    limit, idx, peak, law, envelopes = polytope_conditional(
        witness, prefix, ineq)
    if root is not None:
        idx = root
        _, peak, law = envelopes[root]
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    r = len(ineq[0])-1
    poly = tuple(tuple(map(Q, item)) for item in ineq)
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    sign = signs.pop()
    zeros = (Q(0),)*r
    row0 = _shift_prefix(roots, row+zeros)
    base = row0[k:k+r]
    responses = []
    for j in range(r):
        extra = [Q(0)]*r
        extra[j] = Q(1)
        shifted = _shift_prefix(roots, row+tuple(extra))
        responses.append([shifted[k+i]-base[i] for i in range(r)])
    A = [[responses[j][i] for j in range(r)] for i in range(r)]

    def raw_vec(x):
        moments = [Q(x)**(k+q) for q in range(r)]
        return _solve_linear(A, [moments[q]-base[q] for q in range(r)])

    def g_at(j, x):
        item = poly[j]
        phi = raw_vec(x)
        return item[0]+sum(item[q+1]*phi[q] for q in range(r))

    root_value = idx*idx
    derivative = prod(root_value-b for b in roots if b != root_value)
    cost = lambda x: Q(sign, (x-root_value)*derivative)
    return tuple((Q(x), sum(y[j]*Q(x)**j for j in range(k)) -
                  sum(lam[z]*g_at(j, x) for z, j in enumerate(chosen)) -
                  cost(x)) for x in outside)


def certify_unique_support(witness, prefix, ineq, root=None):
    """Certify unique optimal support and weights from one dual certificate.

    Return (rank, support_size, positive_active) when the dual majorant gap
    is strictly positive off the contact support and the fixed moments plus
    positive-multiplier active constraints have full column rank there.
    Any other attaining law must use only the support and satisfy those
    equations, so full rank proves it equals the reported contact law.
    Return None when this sufficient certificate does not apply.
    """
    limit, idx, peak, law, envelopes = polytope_conditional(
        witness, prefix, ineq)
    if root is not None:
        if root not in envelopes:
            raise ValueError("unknown root in envelope map")
        idx = root
        _, peak, law = envelopes[root]
    y, chosen, lam, bound = polytope_dual_certificate(
        witness, prefix, ineq, root)
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    r = len(ineq[0])-1
    poly = tuple(tuple(map(Q, item)) for item in ineq)
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    sign = signs.pop()
    zeros = (Q(0),)*r
    row0 = _shift_prefix(roots, row+zeros)
    base = row0[k:k+r]
    responses = []
    for j in range(r):
        extra = [Q(0)]*r
        extra[j] = Q(1)
        shifted = _shift_prefix(roots, row+tuple(extra))
        responses.append([shifted[k+i]-base[i] for i in range(r)])
    A = [[responses[j][i] for j in range(r)] for i in range(r)]

    def raw_vec(x):
        moments = [Q(x)**(k+q) for q in range(r)]
        return _solve_linear(A, [moments[q]-base[q] for q in range(r)])

    def g_at(j, x):
        item = poly[j]
        phi = raw_vec(x)
        return item[0]+sum(item[q+1]*phi[q] for q in range(r))

    root_value = idx*idx
    derivative = prod(root_value-b for b in roots if b != root_value)
    cost = lambda x: Q(sign, (x-root_value)*derivative)
    support = tuple(Q(x) for x, w in law if w > 0)
    support_set = set(support)
    gaps = tuple((Q(x),
                  sum(y[j]*Q(x)**j for j in range(k)) -
                  sum(lam[z]*g_at(j, x) for z, j in enumerate(chosen)) -
                  cost(x)) for x in outside)
    if any(gap < 0 for _, gap in gaps):
        raise AssertionError("negative dual gap")
    if any(gap != 0 for x, gap in gaps if x in support_set):
        raise AssertionError("positive gap on reported support")
    if any(gap <= 0 for x, gap in gaps if x not in support_set):
        return None
    positive = tuple(j for j, value in zip(chosen, lam) if value > 0)
    rows = [[x**q for x in support] for q in range(k)]
    rows += [[g_at(j, x) for x in support] for j in positive]
    rank = _matrix_rank(rows)
    if rank != len(support):
        return None
    return rank, len(support), len(positive)


def verify_cubes():
    """Check the three-moment box solver against point and slice solves."""
    checked = interior = slices = 0
    for p in range(4, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                if len(outside) < 4:
                    continue
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                profile = [Q(sum(x**j for x in outside), len(outside))
                           for j in range(7)]
                for a in roots:
                    for j in range(1, len(profile)):
                        profile[j] += a*profile[j-1]
                for k in (1,):
                    if k+3 > len(outside):
                        continue
                    prefix = tuple(profile[:k])
                    c0, c1, c2 = profile[k], profile[k+1], profile[k+2]
                    l0, h0 = c0-Q(50), c0+Q(50)
                    l1, h1 = c1-Q(500), c1+Q(500)
                    l2, h2 = c2-Q(5000), c2+Q(5000)
                    limit, i, peak, law, envelopes = cube_conditional(
                        witness, prefix, l0, h0, l1, h1, l2, h2)
                    assert (l0 <= peak[0] <= h0 and l1 <= peak[1] <= h1 and
                            l2 <= peak[2] <= h2)
                    if (l0 < peak[0] < h0 and l1 < peak[1] < h1 and
                            l2 < peak[2] < h2):
                        interior += 1
                    assert conditional(witness, prefix+peak)[0] == limit
                    for point in ((l0, l1, l2), (h0, h1, h2), (c0, c1, c2),
                                  ((l0+h0)/2, (l1+h1)/2, (l2+h2)/2)):
                        try:
                            exact = conditional(witness, prefix+point)[0]
                        except ValueError:
                            continue
                        assert exact >= limit
                    fixed0 = peak[0]
                    try:
                        box = box_conditional(
                            witness, prefix+(fixed0,), l1, h1, l2, h2)
                    except ValueError:
                        pass
                    else:
                        assert box[0] == limit
                        assert box[2] == (peak[1], peak[2])
                        slices += 1
                    fixed = _shift_prefix(roots, prefix)
                    row0 = _shift_prefix(roots, prefix+(Q(0), Q(0), Q(0)))
                    base = row0[k:k+3]
                    basis = []
                    for j in range(3):
                        extra = [Q(0), Q(0), Q(0)]
                        extra[j] = Q(1)
                        r = _shift_prefix(roots, prefix+tuple(extra))
                        basis.append(tuple(r[k+q]-base[q] for q in range(3)))
                    A = tuple(tuple(basis[j][q] for j in range(3))
                              for q in range(3))
                    for root, (load, triple, contact) in envelopes.items():
                        weights = tuple(w for _, w in contact)
                        nodes = tuple(Q(x) for x, _ in contact)
                        assert sum(weights) == 1
                        for n in range(k):
                            assert sum(w*x**n for x, w in zip(nodes, weights)) == fixed[n]
                        for r in range(3):
                            got = sum(w*x**(k+r) for x, w in zip(nodes, weights))
                            want = base[r]+sum(A[r][j]*triple[j] for j in range(3))
                            assert got == want
                        assert (l0 <= triple[0] <= h0 and
                                l1 <= triple[1] <= h1 and
                                l2 <= triple[2] <= h2)
                    checked += len(envelopes)
    interior_witness = ((3, 4), (0, 0, 1, 1, 0, 0))
    try:
        cube_conditional(interior_witness, (1,), 0, 0, 0, 0, 0, 0)
    except ValueError:
        pass
    else:
        raise AssertionError("empty three-moment box accepted")
    assert interior > 0 or checked > 0
    print(f"{checked} cube-prefix envelopes verified with {interior} interior peaks and {slices} slices")


def verify_polytopes():
    """Check the general three-moment polytope solver against boxes and slices."""
    checked = slices = simplex_cases = strict_couplings = duals = unique_supports = 0
    checked_strict_example = False
    for p in range(4, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                if len(outside) < 4:
                    continue
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                profile = [Q(sum(x**j for x in outside), len(outside))
                           for j in range(7)]
                for a in roots:
                    for j in range(1, len(profile)):
                        profile[j] += a*profile[j-1]
                k = 1
                prefix = tuple(profile[:k])
                c0, c1, c2 = profile[k], profile[k+1], profile[k+2]
                l0, h0 = c0-Q(50), c0+Q(50)
                l1, h1 = c1-Q(500), c1+Q(500)
                l2, h2 = c2-Q(5000), c2+Q(5000)
                box = ((-l0, Q(1), Q(0), Q(0)), (h0, Q(-1), Q(0), Q(0)),
                       (-l1, Q(0), Q(1), Q(0)), (h1, Q(0), Q(-1), Q(0)),
                       (-l2, Q(0), Q(0), Q(1)), (h2, Q(0), Q(0), Q(-1)))
                cube = cube_conditional(
                    witness, prefix, l0, h0, l1, h1, l2, h2)
                poly = polytope3_conditional(witness, prefix, box)
                assert poly[:3] == cube[:3]
                for root in cube[4]:
                    assert poly[4][root][0] == cube[4][root][0]
                    assert poly[4][root][1] == cube[4][root][1]
                checked += len(poly[4])
                for root in poly[4]:
                    dual = polytope_dual_certificate(
                        witness, prefix, box, root)
                    assert all(lam >= 0 for lam in dual[2])
                    slack = polytope_dual_slack(witness, prefix, box, root)
                    support = {x for x, w in poly[4][root][2] if w > 0}
                    assert all(gap >= 0 for _, gap in slack)
                    assert all(gap == 0 for x, gap in slack if x in support)
                    unique = certify_unique_support(
                        witness, prefix, box, root)
                    if all(gap > 0 for x, gap in slack if x not in support):
                        assert unique is not None and unique[0] == unique[1] == len(support)
                        unique_supports += 1
                    else:
                        assert unique is None
                    duals += 1
                # Fixing t2 exactly must reproduce the cube slice.
                slice_ineq = box + ((-c2, Q(0), Q(0), Q(1)),
                                    (c2, Q(0), Q(0), Q(-1)))
                fixed = cube_conditional(
                    witness, prefix, l0, h0, l1, h1, c2, c2)
                sliced = polytope3_conditional(witness, prefix, slice_ineq)
                assert sliced[:3] == fixed[:3]
                slices += 1
                # A coupled simplex budget is bounded and contains the center.
                budget = c0+c1+c2+Q(100)
                simplex = ((-l0, Q(1), Q(0), Q(0)),
                           (-l1, Q(0), Q(1), Q(0)),
                           (-l2, Q(0), Q(0), Q(1)),
                           (budget, Q(-1), Q(-1), Q(-1)))
                simple = polytope3_conditional(witness, prefix, simplex)
                peak = simple[2]
                assert (peak[0] >= l0 and peak[1] >= l1 and peak[2] >= l2 and
                        peak[0]+peak[1]+peak[2] <= budget)
                assert conditional(witness, prefix+peak)[0] == simple[0]
                center = (c0, c1, c2)
                assert conditional(witness, prefix+center)[0] >= simple[0]
                # The simplex lies in this bounding cube, so its scale is larger.
                q0 = budget-l1-l2
                q1 = budget-l0-l2
                q2 = budget-l0-l1
                outer = cube_conditional(
                    witness, prefix, l0, q0, l1, q1, l2, q2)
                assert simple[0] >= outer[0]
                if simple[0] > outer[0]:
                    strict_couplings += 1
                if p == 5 and d == 1 and indices == (5,):
                    assert simple[0] > Q(10277, 10000)*outer[0]
                    strict_dual = polytope_dual_certificate(
                        witness, prefix, simplex)
                    assert 3 in strict_dual[1]
                    assert strict_dual[2][strict_dual[1].index(3)] > 0
                    checked_strict_example = True
                for root in simple[4]:
                    dual = polytope_dual_certificate(
                        witness, prefix, simplex, root)
                    assert all(lam >= 0 for lam in dual[2])
                    slack = polytope_dual_slack(witness, prefix, simplex, root)
                    support = {x for x, w in simple[4][root][2] if w > 0}
                    assert all(gap >= 0 for _, gap in slack)
                    assert all(gap == 0 for x, gap in slack if x in support)
                    unique = certify_unique_support(
                        witness, prefix, simplex, root)
                    if all(gap > 0 for x, gap in slack if x not in support):
                        assert unique is not None and unique[0] == unique[1] == len(support)
                        unique_supports += 1
                    else:
                        assert unique is None
                    duals += 1
                simplex_cases += 1
    # Prefix length two saturates the five-node support with three varying errors.
    witness = ((6,), tuple(Q(1) if i == 6 else Q(0) for i in range(1, 7)))
    outside = (1, 4, 9, 16, 25)
    profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(6)]
    for a in (36,):
        for j in range(1, len(profile)):
            profile[j] += a*profile[j-1]
    prefix = tuple(profile[:2])
    center = profile[2:5]
    low = [center[j]-Q(50*(10**j)) for j in range(3)]
    high = [center[j]+Q(50*(10**j)) for j in range(3)]
    box = []
    for j in range(3):
        row = [Q(0)]*4
        row[0], row[j+1] = -low[j], Q(1)
        box.append(tuple(row))
        row = [Q(0)]*4
        row[0], row[j+1] = high[j], Q(-1)
        box.append(tuple(row))
    result = polytope3_conditional(witness, prefix, box)
    peak = result[2]
    assert all(low[j] <= peak[j] <= high[j] for j in range(3))
    assert conditional(witness, prefix+peak)[0] == result[0]
    for root in result[4]:
        dual = polytope_dual_certificate(witness, prefix, box, root)
        assert all(lam >= 0 for lam in dual[2])
        duals += 1
        if certify_unique_support(witness, prefix, box, root) is not None:
            unique_supports += 1
    checked += len(result[4])
    try:
        polytope_dual_certificate(witness, prefix, box, root=99)
    except ValueError:
        pass
    else:
        raise AssertionError("unknown dual root accepted")
    interior_witness = ((3, 4), (0, 0, 1, 1, 0, 0))
    for bad in ((), ((0, 0, 1),), ((-1, 0, 0, 0), (1, 0, 0, 0))):
        try:
            polytope3_conditional(interior_witness, (1,), bad)
        except ValueError:
            pass
        else:
            raise AssertionError("bad three-moment polytope accepted")
    assert checked > 0 and slices > 0 and simplex_cases > 0
    assert strict_couplings >= 1 and checked_strict_example
    assert unique_supports > 0
    print(f"{checked} polytope envelopes verified with {slices} exact slices, "
          f"{simplex_cases} simplex budgets, {strict_couplings} strict couplings, "
          f"{duals} dual certificates and {unique_supports} unique supports")


def verify_general_polytopes():
    """Check arbitrary-dimensional polytope envelopes against cube slices."""
    checked = slices = budgets = duals = strict_support = unique_supports = 0
    cases = [
        ((6,), tuple(Q(1) if i == 6 else Q(0) for i in range(1, 7)),
         (36,), (1, 4, 9, 16, 25)),
        ((6, 7), tuple(Q(1) if i in (6, 7) else Q(0) for i in range(1, 8)),
         (36, 49), (1, 4, 9, 16, 25)),
    ]
    for indices, weights, roots, outside in cases:
        witness = indices, weights
        profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(6)]
        for a in roots:
            for j in range(1, len(profile)):
                profile[j] += a*profile[j-1]
        prefix = (profile[0],)
        center = profile[1:5]
        low = [center[j]-Q(50*(10**j)) for j in range(4)]
        high = [center[j]+Q(50*(10**j)) for j in range(4)]
        box = []
        for j in range(4):
            row = [Q(0)]*5
            row[0], row[j+1] = -low[j], Q(1)
            box.append(tuple(row))
            row = [Q(0)]*5
            row[0], row[j+1] = high[j], Q(-1)
            box.append(tuple(row))
        result = polytope_conditional(witness, prefix, box)
        peak = result[2]
        assert all(low[j] <= peak[j] <= high[j] for j in range(4))
        assert conditional(witness, prefix+peak)[0] == result[0]
        assert conditional(witness, prefix+tuple(center))[0] >= result[0]
        for root in result[4]:
            dual = polytope_dual_certificate(witness, prefix, box, root)
            assert all(lam >= 0 for lam in dual[2])
            slack = polytope_dual_slack(witness, prefix, box, root)
            assert all(gap >= 0 for _, gap in slack)
            support = {x for x, w in result[4][root][2] if w > 0}
            assert all(gap == 0 for x, gap in slack if x in support)
            unique = certify_unique_support(witness, prefix, box, root)
            if all(gap > 0 for x, gap in slack if x not in support):
                strict_support += 1
                assert unique is not None and unique[0] == unique[1] == len(support)
                unique_supports += 1
            else:
                assert unique is None
            duals += 1
        checked += len(result[4])
        # Fixing t0 leaves a three-error cube with prefix (1,center[0]).
        fixed0 = box+[(-center[0], Q(1), Q(0), Q(0), Q(0)),
                      (center[0], Q(-1), Q(0), Q(0), Q(0))]
        sliced0 = polytope_conditional(witness, prefix, fixed0)
        cube = cube_conditional(witness, prefix+(center[0],),
                                low[1], high[1], low[2], high[2], low[3], high[3])
        assert sliced0[2][0] == center[0]
        assert sliced0[0] == cube[0] and sliced0[1] == cube[1]
        assert sliced0[2][1:] == cube[2]
        slices += 1
        # Fixing t3 leaves the original three-moment polytope problem.
        box3 = []
        for j in range(3):
            row = [Q(0)]*4
            row[0], row[j+1] = -low[j], Q(1)
            box3.append(tuple(row))
            row = [Q(0)]*4
            row[0], row[j+1] = high[j], Q(-1)
            box3.append(tuple(row))
        fixed3 = box+[(-center[3], Q(0), Q(0), Q(0), Q(1)),
                      (center[3], Q(0), Q(0), Q(0), Q(-1))]
        sliced3 = polytope_conditional(witness, prefix, fixed3)
        poly3 = polytope3_conditional(witness, prefix, box3)
        assert sliced3[2][3] == center[3]
        assert sliced3[0] >= poly3[0]
        assert conditional(witness, prefix+sliced3[2])[0] == sliced3[0]
        slices += 1
        # A coupled four-moment simplex budget remains bounded and nonempty.
        budget = sum(center)+Q(200)
        simplex = []
        for j in range(4):
            row = [Q(0)]*5
            row[0], row[j+1] = -low[j], Q(1)
            simplex.append(tuple(row))
        simplex.append((budget, Q(-1), Q(-1), Q(-1), Q(-1)))
        simple = polytope_conditional(witness, prefix, simplex)
        peak = simple[2]
        assert all(peak[j] >= low[j] for j in range(4))
        assert sum(peak) <= budget
        assert conditional(witness, prefix+peak)[0] == simple[0]
        for root in simple[4]:
            dual = polytope_dual_certificate(witness, prefix, simplex, root)
            assert all(lam >= 0 for lam in dual[2])
            slack = polytope_dual_slack(witness, prefix, simplex, root)
            assert all(gap >= 0 for _, gap in slack)
            support = {x for x, w in simple[4][root][2] if w > 0}
            assert all(gap == 0 for x, gap in slack if x in support)
            unique = certify_unique_support(witness, prefix, simplex, root)
            if all(gap > 0 for x, gap in slack if x not in support):
                strict_support += 1
                assert unique is not None and unique[0] == unique[1] == len(support)
                unique_supports += 1
            else:
                assert unique is None
            duals += 1
        budgets += 1
    for bad in ((), ((0, 1), (0, 1, 2)), ((-1, 1), (-2, -1))):
        try:
            polytope_conditional(witness, prefix, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("bad general polytope accepted")
    assert checked == 3 and slices == 4 and budgets == 2 and strict_support > 0
    assert unique_supports == strict_support
    print(f"{checked} general polytope envelopes verified with {slices} cube slices, "
          f"{budgets} four-moment simplex budgets, {duals} dual certificates, "
          f"{strict_support} strict zero-gap supports and {unique_supports} "
          f"unique supports")


def box_conditional(witness, prefix, low0, high0, low1, high1):
    """Sharp common scale when the next two raw errors vary in a box.

    The prefix is fixed.  The two following raw normalized errors range
    independently over [low0,high0] and [low1,high1].  Extreme laws have
    at most k+2 support nodes.  Return scale, limiting root, the maximizing
    raw pair, its contact law, and per-root envelope data.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    l0, h0, l1, h1 = map(Q, (low0, high0, low1, high1))
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or
            l0 > h0 or l1 > h1):
        raise ValueError("invalid witness, prefix or two-moment box")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    row00 = _shift_prefix(roots, row+(Q(0), Q(0)))
    row10 = _shift_prefix(roots, row+(Q(1), Q(0)))
    row01 = _shift_prefix(roots, row+(Q(0), Q(1)))
    fixed = row00[:k]
    base0, base1 = row00[k], row00[k+1]
    slope = row10[k+1]-base1
    if (row10[k]-base0 != 1 or row01[k]-base0 != 0 or
            row01[k+1]-base1 != 1):
        raise AssertionError("unexpected raw-to-filtered moment map")

    candidates = []

    def add(nodes, law, t0, t1):
        if min(law, default=0) >= 0:
            candidates.append((tuple(map(Q, nodes)), tuple(map(Q, law)),
                               Q(t0), Q(t1)))

    def moments(nodes, law):
        return (sum(w*x**k for x, w in zip(nodes, law)),
                sum(w*x**(k+1) for x, w in zip(nodes, law)))

    def recover_t(nodes, t0, t1):
        data = fixed + (base0+t0, base1+slope*t0+t1)
        return recover_weights(nodes, data)

    def restrict(interval, const, coef):
        left, right = interval
        if coef > 0:
            left = max(left, -const/coef)
        elif coef < 0:
            right = min(right, -const/coef)
        elif const < 0:
            return None
        return (left, right) if left <= right else None

    for size in range(k, min(k+2, len(outside))+1):
        for nodes in combinations(outside, size):
            if size == k:
                law = recover_weights(nodes, fixed)
                if min(law, default=0) >= 0:
                    mk, mk1 = moments(nodes, law)
                    t0 = mk-base0
                    t1 = mk1-base1-slope*t0
                    if l0 <= t0 <= h0 and l1 <= t1 <= h1:
                        add(nodes, law, t0, t1)
            elif size == k+1:
                w0 = recover_weights(nodes, fixed+(base0,))
                w1 = recover_weights(nodes, fixed+(base0+1,))
                dw = tuple(b-a for a, b in zip(w0, w1))
                mk0, mk1_0 = moments(nodes, w0)
                _, mk1_1 = moments(nodes, w1)
                dm = mk1_1-mk1_0
                t1_const = mk1_0-base1
                t1_coef = dm-slope
                interval = (l0, h0)
                for const, coef in zip(w0, dw):
                    interval = restrict(interval, const, coef)
                    if interval is None:
                        break
                if interval is not None:
                    interval = restrict(interval, t1_const-l1, t1_coef)
                    interval = (None if interval is None else
                                restrict(interval, h1-t1_const, -t1_coef))
                if interval is not None:
                    for t0 in {interval[0], interval[1]}:
                        law = tuple(a+t0*b for a, b in zip(w0, dw))
                        t1 = t1_const+t1_coef*t0
                        add(nodes, law, t0, t1)
            else:
                w00 = recover_t(nodes, Q(0), Q(0))
                w10 = recover_t(nodes, Q(1), Q(0))
                w01 = recover_t(nodes, Q(0), Q(1))
                dw0 = tuple(b-a for a, b in zip(w00, w10))
                dw1 = tuple(b-a for a, b in zip(w00, w01))
                poly = [(l0, l1), (h0, l1), (h0, h1), (l0, h1)]
                for a, b, c in zip(w00, dw0, dw1):
                    poly = _clip_polygon(poly, a, b, c)
                    if not poly:
                        break
                for t0, t1 in poly:
                    law = tuple(a+b*t0+c*t1
                                for a, b, c in zip(w00, dw0, dw1))
                    add(nodes, law, t0, t1)

    if not candidates:
        raise ValueError("no feasible two-moment pair in the box")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t0, t1 in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t0, t1, tuple(zip(nodes, law))
        load, t0, t1, law = best
        envelopes[i] = load, (t0, t1), law
        if load > 0:
            limits.append((v[i-1]/load, i, (t0, t1), law))
    if not limits:
        raise ValueError("no positive load in the two-moment box")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def verify_boxes():
    """Check the two-moment box solver against exact point prefixes."""
    checked = interior = slices = 0
    for p in range(4, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                if len(outside) < 3:
                    continue
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                profile = [Q(sum(x**j for x in outside), len(outside))
                           for j in range(6)]
                for a in roots:
                    for j in range(1, len(profile)):
                        profile[j] += a*profile[j-1]
                for k in (1, 2):
                    if k+2 > len(outside):
                        continue
                    prefix = tuple(profile[:k])
                    c0, c1 = profile[k], profile[k+1]
                    l0, h0 = c0-Q(50), c0+Q(50)
                    l1, h1 = c1-Q(500), c1+Q(500)
                    limit, i, peak, law, envelopes = box_conditional(
                        witness, prefix, l0, h0, l1, h1)
                    assert l0 <= peak[0] <= h0 and l1 <= peak[1] <= h1
                    if l0 < peak[0] < h0 and l1 < peak[1] < h1:
                        interior += 1
                    assert conditional(witness, prefix+peak)[0] == limit
                    for point in ((l0, l1), (h0, h1), (c0, c1),
                                  ((l0+h0)/2, (l1+h1)/2)):
                        try:
                            exact = conditional(witness, prefix+point)[0]
                        except ValueError:
                            continue
                        assert exact >= limit
                    fixed0 = peak[0]
                    if l1 <= peak[1] <= h1:
                        try:
                            seq = interval_conditional(
                                witness, prefix+(fixed0,), l1, h1)
                        except ValueError:
                            pass
                        else:
                            box = box_conditional(
                                witness, prefix, fixed0, fixed0, l1, h1)
                            assert box[0] == seq[0] and box[1] == seq[1]
                            assert box[2][0] == fixed0 and box[2][1] == seq[2]
                            slices += 1
                    fixed = _shift_prefix(roots, prefix)
                    row00 = _shift_prefix(roots, prefix+(Q(0), Q(0)))
                    base0, base1 = row00[k], row00[k+1]
                    slope = (_shift_prefix(roots, prefix+(Q(1), Q(0)))[k+1]
                             - base1)
                    for root, (load, pair, contact) in envelopes.items():
                        weights = tuple(w for _, w in contact)
                        nodes = tuple(Q(x) for x, _ in contact)
                        assert sum(weights) == 1
                        for n in range(k):
                            assert sum(w*x**n for x, w in zip(nodes, weights)) == fixed[n]
                        assert sum(w*x**k for x, w in zip(nodes, weights)) == base0+pair[0]
                        assert sum(w*x**(k+1) for x, w in zip(nodes, weights)) == base1+slope*pair[0]+pair[1]
                        assert l0 <= pair[0] <= h0 and l1 <= pair[1] <= h1
                    checked += len(envelopes)
    witness = ((1,), (Q(1, 3), 0, 0, 0, 0))
    try:
        box_conditional(witness, (1,), 0, 0, 0, 0)
    except ValueError:
        pass
    else:
        raise AssertionError("empty two-moment box accepted")
    witness = ((3, 4), (0, 0, 1, 1, 0, 0))
    for box in ((2, 1, 0, 1), (1, 2, 2, 1), (1, 2, 1, 2)):
        try:
            box_conditional(witness, (1,), *box)
        except ValueError:
            pass
        else:
            raise AssertionError("bad two-moment box accepted")
    assert interior > 0 and slices > 0
    print(f"{checked} box-prefix envelopes verified with {interior} interior peaks and {slices} slices")


def verify_intervals():
    """Check the interval-prefix solver against exact point prefixes."""
    checked = interior_peaks = 0
    # One fixed moment (the total mass) must reproduce range_scale.
    interior = ((3, 4), (0, 0, 1, 1, 0, 0))
    limit, i, peak, law, envelopes = interval_conditional(interior, (1,), 26, 61)
    expected = range_scale(interior, 26, 61)
    assert (limit, i, peak) == (expected[0], expected[1], expected[2]+25)
    assert envelopes[3][0] == Q(1, 35) and envelopes[4][0] == Q(1, 63)
    assert law == ((4, Q(1)),)
    for p in range(4, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                if len(outside) < 3:
                    continue
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                # Uniform filtered law moments, inverted to raw error prefixes.
                profile = [Q(sum(x**j for x in outside), len(outside))
                           for j in range(3)]
                for a in roots:
                    for j in range(1, len(profile)):
                        profile[j] += a*profile[j-1]
                center = profile[2]
                low, high = center-Q(50), center+Q(50)
                limit, i, peak, law, envelopes = interval_conditional(
                    witness, tuple(profile[:2]), low, high)
                assert low <= peak <= high
                if low < peak < high:
                    interior_peaks += 1
                prefix = tuple(profile[:2])
                assert conditional(witness, prefix+(peak,))[0] == limit
                for point in (low, high, center, (low+high)/2):
                    try:
                        exact = conditional(witness, prefix+(point,))[0]
                    except ValueError:
                        continue
                    assert exact >= limit
                for point in (low, center, high):
                    try:
                        exact = conditional(witness, prefix+(point,))[0]
                    except ValueError:
                        continue
                    assert interval_conditional(witness, prefix, point, point)[0] == exact
                base = _shift_prefix(roots, prefix+(Q(0),))[-1]
                fixed = _shift_prefix(roots, prefix)
                for root, (load, raw, contact) in envelopes.items():
                    law_weights = tuple(w for _, w in contact)
                    nodes = tuple(Q(x) for x, _ in contact)
                    assert sum(law_weights) == 1
                    for n in range(2):
                        assert sum(w*x**n for x, w in zip(nodes, law_weights)) == fixed[n]
                    assert sum(w*x**2 for x, w in zip(nodes, law_weights)) == raw+base
                    assert low <= raw <= high
                checked += len(envelopes)
    # The whole prefix case must agree with the exact-prefix solver.
    witness = ((1,), (Q(1, 3), 0, 0, 0, 0))
    outside = (4, 9, 16, 25)
    profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(6)]
    for j in range(1, 6):
        profile[j] += profile[j-1]
    prefix = tuple(profile[:4])
    exact = conditional(witness, prefix)[0]
    assert interval_conditional(witness, prefix, profile[4], profile[4])[0] == exact
    # Invalid inputs and an empty next-moment slice must be rejected.
    for args in ((interior, (1,), 61, 26), (interior, (1,), 0, 0),
                 (interior, (2,), 26, 61), (interior, (1, 2, 3, 4, 5), 1, 2)):
        try:
            interval_conditional(*args)
        except ValueError:
            pass
        else:
            raise AssertionError("bad interval prefix accepted")
    assert interior_peaks > 0
    print(f"{checked} interval-prefix envelopes verified with {interior_peaks} interior peaks")


if __name__ == "__main__":
    from error_rays import error_ray
    checked = 0
    for p in range(4, 9):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                witness = indices, tuple(i if i in indices else 0 for i in range(1, p+1))
                outside = [i*i for i in range(1, p+1) if i not in indices]
                profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(p-d)]
                for i in indices:
                    for j in range(1, len(profile)):
                        profile[j] += i*i*profile[j-1]
                limits = [conditional(witness, profile[:k])[0] for k in range(1, p-d+1)]
                assert limits == sorted(limits)
                assert limits[1] == uniform_scale(witness, profile[1])[0]
                assert limits[-1] == error_ray(witness, profile)[0]
                checked += len(limits)
    print(checked, "prefix scales")
    verify_intervals()
    verify_boxes()
    verify_cubes()
    verify_polytopes()
    verify_general_polytopes()
