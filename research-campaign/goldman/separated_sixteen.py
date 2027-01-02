"""OpenAI Codex. Sixteen contours with joint area and strip tests."""
from math import isqrt
from separated_strip import Q, factorial, positive, plus, norm_square, check, r, beta, W

cuts = (0, 44, 122, 170, 240, 322, 430, 535, 630, 720, 790, 830, 860, 880, 905, 930, 978)
rows = [
    tuple(map(Q, row.split()))
    for row in (
        "0.9999 2.00021 2.32427",
        "0.85 2.05602 2.35701",
        "0.67 2.17084 2.50117",
        "0.56 2.34933 2.69001",
        "0.48 2.56511 2.97023",
        "0.4 2.90076 3.43792",
        "0.32 3.44526 4.29988",
        "0.25 4.25008 5.73746",
        "0.195 5.32323 7.9701",
        "0.15 6.81668 11.60267",
        "0.11 9.20092 19.07402",
        "0.08 12.58001 32.74833",
        "0.05 20.05001 75.06461",
        "0.025 40.02501 264.85169",
        "0.01 100.01001 1505.39005",
        "0.005 200.00501 6060.0107",
    )
]
proposals = [
    (-198, 20, -3, -2),
    (9173020, 509689, 18070, -144),
    (17167164, 1470032, 9670, -13405),
    (23940670, 2667512, 41190, -22632),
    (30122772, 4165259, 146010, -26690),
    (35054696, 5525690, 272453, -25229),
    (39299635, 6829378, 405101, -23741),
    (42791119, 7957620, 521903, -22507),
    (45738564, 8909930, 605275, -21632),
    (48243464, 9825580, 723435, -20473),
    (50675460, 10731667, 830022, -19283),
    (52881536, 11611853, 954412, -14201),
    (54796682, 12328850, 1030495, -12425),
    (56309199, 12977091, 1145443, -3727),
    (57713276, 13573044, 1248409, 2718),
    (58991650, 13878447, 1245516, 5272),
    (59465987, 13908740, 1250991, 9117),
    (60248885, 14227448, 1302145, 10098),
    (61111809, 14549783, 1340043, 11919),
    (61613436, 14703267, 1358792, 12753),
    (62703083, 14926414, 1337073, 13921),
]


knots = {10*i: row for i,row in enumerate(proposals)}
knots[197] = (62275136, 14965409, 1393953, 14698)
prices = list(map(Q,'.45 .22 .12 .07 .04 .02 .01'.split()))+[Q(0)]*8


def price():
    rate, p = Q('.999'), 25000
    assert 0 < r < 1 < r*W and 21**2*(1-(r*W)**(-2)) > 1
    assert W/(W-1) < 8 and beta < p
    assert cuts[0] == 0 and cuts[-1] == 2*489 < 1000
    assert len(cuts) == len(rows)+1 and all(i < j for i,j in zip(cuts,cuts[1:]))
    for k,(t,R,L) in enumerate(rows):
        assert 0 < t < 1 and R > 1/t
        if t == Q('.9999'):
            assert R > 2/t
        else:
            assert R**2 > 1/t**2+2
            m = prices[k-1]
            assert m >= 0
            v = (2+3*m*R)**2+9*m*m/2
            D = 10**12
            b = Q(isqrt(int(v*D**2))+1,D)
            assert b>0 and b*b>=v
            e = R**2-1/t**2+m*(R**3-1/t**3)-b
            assert e>0
            h = (R-1/t)**2+e**2/(2+3*m*m)
            assert sum(h**i/factorial(i) for i in range(15)) > 1/(1-t*t)
        assert L**4 > 4 and 2*L > R+2
        for j in cuts[k:k+2]:
            s = Q(j,1000)
            power = (beta/4)**1000*(W*L)**489*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000
    assert 8064**2*p**3*rate**(2*p)<1
    assert Q(p+1,p)**3*rate**2<1


def cell(i,n):
    a = Q(2*i+1,n)
    j = max(k for k in knots if k <= 100*a)
    h = min(k for k in knots if k > 100*a)
    theta = (100*a-j)/(h-j)
    B = [1]+[Q(round(x+theta*(y-x)),10**8)
             for x,y in zip(knots[j],knots[h],strict=True)]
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
