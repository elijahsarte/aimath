"""OpenAI Codex. Rational checks for degree 12p/25 with quartic filters."""
from separated_radial import Q, factorial, positive, plus, mul, scale

u, r = Q('.73'), Q('.793')
W, beta = u*(1+u), (1+u)/u
cuts = (0, 85, 160, 310, 560, 760, 886, 960)
rows = [
    tuple(map(Q, row.split()))
    for row in (
        '.9999 2.0003 2.3163', '.74 2.189 2.4431', '.56 2.4 2.7040',
        '.38 3.027 3.5837', '.22 4.769 6.6403', '.105 9.63 20.8641',
        '.04 25.041 123.12',
    )
]
proposals = [
    (0, 0, 0, 0),
    (8357200, 436509, 18209, 625),
    (16221996, 1487260, 70416, -1892),
    (23073612, 2737929, 107765, -16357),
    (29207382, 4250676, 248902, -14259),
    (34197938, 5445294, 247267, -42766),
    (37967491, 6472633, 325672, -41075),
    (41522795, 7604125, 477933, -36778),
    (45163380, 8904917, 660074, -23887),
    (48617772, 10336996, 917010, -867),
    (51727329, 11455708, 1009109, -11313),
    (54025574, 12271343, 1077526, -14771),
    (55690679, 12903537, 1169334, -7291),
    (57469458, 13599828, 1249973, 335),
    (58646188, 14124979, 1372545, 10605),
    (59879413, 14693133, 1489944, 23166),
    (61049222, 15243942, 1603453, 34788),
    (62273405, 15740960, 1675567, 45362),
    (63183925, 16123210, 1765260, 43974),
    (64370059, 16604917, 1798895, 45784),
    (65169714, 16902686, 1837961, 48128),
]


def norm_square(B, a, R):
    """Return |B(w)|² and |w|^(2 deg B) at w = -a + R exp(iθ)."""
    y = [(a+R)**2, -4*a*R]
    z = [-2*(a+R), 4*R]
    powers = [[2], z]
    for _ in range(2, len(B)):
        powers.append(plus(mul(z, powers[-1]), scale(mul(y, powers[-2]), -1)))
    f, s = [], [1]
    for j, b in enumerate(B):
        f = plus(f, scale(s, b*b))
        for i in range(j+1, len(B)):
            f = plus(f, scale(mul(s, powers[i-j]), b*B[i]))
        if j+1 < len(B):
            s = mul(s, y)
    return f, s


def radius(t, R):
    assert 0 < t < 1 and R > 1/t
    if t == Q('.9999'):
        assert 2/t < R
    elif t == Q('.74'):
        v, l = Q('.96'), Q('.25')
        tail = v**602/(301*(1-v*v))
        bound = sum((t**j-l*v**j)**2/j for j in range(1, 301))+tail
        assert 0 < l < 1 and 0 < t < v < 1 and 1/t+l/v < R
        assert bound < (R-1/t-l/v)**2
    else:
        z = (R-1/t)**2
        assert sum(z**i/factorial(i) for i in range(9)) > 1/(1-t*t)


def price():
    rate, p = Q('.999'), 24000
    assert 0 < r < 1 < r*W and 400*(1-(r*W)**(-2)) > 1
    assert W/(W-1) < 5 and beta < p
    assert cuts[0] == 0 and cuts[-1] == 2*480 < 1000
    assert len(cuts) == len(rows)+1 and all(i < j for i, j in zip(cuts, cuts[1:]))
    for k, (t, R, L) in enumerate(rows):
        radius(t, R)
        assert L**4 > 4 and 2*L > R+2
        for j in cuts[k:k+2]:
            s = Q(j, 1000)
            power = (beta/4)**1000*(W*L)**480*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000
    assert 4800**2*p**3*rate**(2*p) < 1
    assert Q(p+1, p)**3*rate**2 < 1


def cell(i, n):
    a = Q(2*i+1, n)
    j = int(10*a)
    B = [1]+[Q(round(x+(10*a-j)*(y-x)), 10**8)
             for x, y in zip(proposals[j], proposals[j+1], strict=True)]
    M = sum(c*(-r)**k for k, c in enumerate(B))-Q(1, 100000)
    assert len(B) == 5 and M > Q(1, 2) and sum(map(abs, B)) < 2
    counts = []
    for _, R, L in rows:
        f, s = norm_square(B, a, R+Q(1, n))
        k = positive(plus([L**8*M*M], scale(mul(f, s), -1)))
        if not k:
            break
        counts.append(k)
    else:
        g, _ = norm_square(B, 0, r)
        h = positive(plus(g, [-M*M]))
        if h:
            return [counts+[h]]
    assert n < 3200, (i, n, j, len(counts))
    return cell(2*i, 2*n)+cell(2*i+1, 2*n)


if __name__ == '__main__':
    assert __debug__ and len(proposals) == 21
    price()
    checks = [v for i in range(100) for v in cell(i, 100)]
    print('cells, leaves per circle', len(checks), list(map(sum, zip(*checks, strict=True))))
