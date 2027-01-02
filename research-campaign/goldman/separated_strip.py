"""OpenAI Codex. Joint area and oddification estimates at slope 97/200."""
from math import isqrt
from separated_quartic import Q, factorial, positive, plus, mul, scale, norm_square

u, r = Q('.69'), Q('.8586')
W, beta = u*(1+u), (1+u)/u
cuts = (0, 85, 160, 310, 560, 760, 886, 970)
rows = [
    tuple(map(Q, row.split()))
    for row in (
        '.9999 2.0003 2.3180', '.74 2.1152 2.4436', '.56 2.3509 2.7017',
        '.38 3.0123 3.5702', '.22 4.7655 6.5733', '.105 9.6289 20.4114',
        '.04 25.0401 116.30',
    )
]
proposals = [
    (-155, 12, -1, -1),
    (7603238, 246189, 31085, -2488),
    (15121795, 849062, 4582, -385),
    (21735019, 1754874, -4143, 1061),
    (28021797, 3215468, 110215, 5957),
    (33044855, 4409836, 107214, -23869),
    (36868908, 5342237, 120480, -35016),
    (40465500, 6530444, 252374, -33145),
    (43939907, 7820474, 423670, -27095),
    (47309705, 9215188, 642758, -15049),
    (50343569, 10475125, 824637, -8786),
    (52396296, 11255163, 916338, -10405),
    (54345566, 11916913, 949670, -13610),
    (55951206, 12381884, 975294, -11102),
    (56868550, 12813137, 1091261, -653),
    (58023886, 13379306, 1213031, 9546),
    (59091524, 13939488, 1343257, 22896),
    (60187658, 14402828, 1415505, 24897),
    (60948010, 14560992, 1401335, 25202),
    (61258438, 14599824, 1409091, 25675),
    (61898399, 14845681, 1441382, 27314),
]


def norm_param(B, y, z):
    """Compute |B(w)|² and |w|⁸ from y=|w|² and z=2Re(w)."""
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


def price():
    rate, p = Q('.999'), 25000
    assert 0 < r < 1 < r*W and 21**2*(1-(r*W)**(-2)) > 1
    assert W/(W-1) < 8 and beta < p
    assert cuts[0] == 0 and cuts[-1] == 2*485 < 1000
    assert len(cuts) == len(rows)+1 and all(i < j for i,j in zip(cuts,cuts[1:]))
    for k,(t,R,L) in enumerate(rows):
        assert 0 < t < 1 and R > 1/t
        if t == Q('.9999'):
            assert R > 2/t
        else:
            assert R**2 > 1/t**2+2
            h = (R-1/t)**2+(R**2-1/t**2-2)**2/2
            assert sum(h**i/factorial(i) for i in range(15)) > 1/(1-t*t)
        assert L**4 > 4 and 2*L > R+2
        for j in cuts[k:k+2]:
            s = Q(j,1000)
            power = (beta/4)**1000*(W*L)**485*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000
    assert 8064**2*p**3*rate**(2*p)<1
    assert Q(p+1,p)**3*rate**2<1


def check(B, M, a, delta, t, R, L):
    R += delta
    H = Q(8,3)*(1+t**(-2))-(a-delta)**2
    assert H > 0
    def test(y,z):
        f,s = norm_param(B,y,z)
        return positive(plus([L**8*M*M],scale(mul(f,s),-1)))
    def arc(x0,x1):
        return test([a*a+R*R-2*a*x0,-2*a*(x1-x0)],[2*(x0-a),2*(x1-x0)])
    if H >= R*R:
        return arc(-R,R)
    D = 10**7
    low = Q(isqrt(int((R*R-H)*D**2)),D)
    high = low+Q(1,D)
    assert 0 <= low <= high and low**2 <= R*R-H <= high**2
    x = [-high-a,2*high]
    tests = (arc(-R,-low),arc(low,R),test(plus(mul(x,x),[H]),scale(x,2)))
    return sum(tests) if min(tests)>0 else 0


def cell(i,n):
    a = Q(2*i+1,n)
    j = int(10*a)
    B = [1]+[Q(round(x+(10*a-j)*(y-x)),10**8)
             for x,y in zip(proposals[j],proposals[j+1],strict=True)]
    M = sum(c*(-r)**k for k,c in enumerate(B))-Q(1,100000)
    assert len(B)==5 and M>Q(1,2) and sum(map(abs,B))<2
    counts = []
    for row in rows:
        k = check(B,M,a,Q(1,n),*row)
        if not k:
            break
        counts.append(k)
    else:
        g,_ = norm_square(B,0,r)
        h = positive(plus(g,[-M*M]))
        if h:
            return [counts+[h]]
    assert n < 3200,(i,n,j,len(counts))
    return cell(2*i,2*n)+cell(2*i+1,2*n)


if __name__ == '__main__':
    assert __debug__ and len(proposals) == 21
    price()
    checks = [v for i in range(100) for v in cell(i,100)]
    print('cells, leaves per contour',len(checks),list(map(sum,zip(*checks,strict=True))))
