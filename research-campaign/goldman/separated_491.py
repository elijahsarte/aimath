"""OpenAI Codex. Independent price and coverage at slope 491/1000."""
from math import isqrt
from separated_sixteen import (Q, factorial, positive, plus, norm_square, check,
                               beta, W, cuts as prior, rows as contours,
                               prices)

r = 1/W
cuts = (0,40,128,*prior[3:-1],982)
bounds = list(map(Q,"2.318803 2.347168 2.497383 2.680244 2.958259 3.422022 4.276094 5.699023 7.906111 11.491923 18.853738 32.298933 73.784781 259.002432 1461.760471 5851.091893".split()))
rows = [(t,R,H) for (t,R,_),H in zip(contours,bounds,strict=True)]
knots = {
    0: (-198, 20, -3, -2),
    10: (9173020, 509689, 18070, -144),
    20: (17167164, 1470032, 9670, -13405),
    30: (23940670, 2667512, 41190, -22632),
    40: (30122772, 4165259, 146010, -26690),
    50: (35054696, 5525690, 272453, -25229),
    60: (39299635, 6829378, 405101, -23741),
    70: (42791119, 7957620, 521903, -22507),
    80: (45738564, 8909930, 605275, -21632),
    90: (48243464, 9825580, 723435, -20473),
    100: (50675460, 10731667, 830022, -19283),
    110: (52881536, 11611853, 954412, -14201),
    120: (54143855, 11952002, 977819, -12929),
    125: (54861193, 12289981, 1053684, -4746),
    130: (55722605, 12602823, 1080878, -5379),
    136: (56915718, 13059255, 1194431, 59),
    138: (57547894, 13261401, 1145415, -731),
    140: (57420837, 13252289, 1194133, 1997),
    142: (57521338, 13357233, 1203211, 643),
    144: (57507234, 13364947, 1218626, 1311),
    146: (57941779, 13472720, 1198378, 3392),
    148: (58074325, 13558753, 1227516, 2723),
    150: (58275404, 13591256, 1216938, 841),
    152: (58808738, 13660311, 1194120, 928),
    160: (59465987, 13908740, 1250991, 9117),
    170: (60109868, 14006633, 1229862, 8232),
    180: (60668116, 14243943, 1279387, 12070),
    185: (60480609, 14171280, 1293368, 8308),
    188: (60902951, 14349728, 1329776, 10851),
    190: (60876561, 14305151, 1290395, 11766),
    192: (60983211, 14357788, 1307635, 10436),
    194: (61280127, 14472740, 1313231, 12381),
    195: (61230848, 14460153, 1323264, 11486),
    196: (61348360, 14505163, 1324723, 11916),
    197: (61448549, 14542691, 1327377, 12294),
    Q("197.4"): (61464301, 14546823, 1327690, 12341),
    Q("197.8"): (61494477, 14543414, 1322508, 12329),
    198: (61543351, 14543870, 1316946, 12162),
    199: (61737424, 14554735, 1308200, 12152),
    200: (60618473, 14085536, 1260715, 12582),
}


def price():
    rate, p = Q('.9995'), 32600
    assert 0 < r < 1 and r*W == 1
    a = 1/beta
    assert 0 < a < 1 and W**2/(W**2-1) < 4
    assert Q(22,7)/(8*a*(1-a)) < Q('1.14')**4
    assert all((R+2)**3 < Q('5.2')*L**3 for t,R,L in rows)
    assert Q(2*p+1,2*(p+1))*Q(p,p+1) > Q('.99')
    assert 2*(1+beta/(2*p))*Q('1.14')*2*Q('5.2') < 24*Q('.99')
    assert 24**4*p**5*rate**(4*p) < 1
    assert Q(p+1,p)**5 * rate**4 < 1
    assert cuts[0] == 0 and cuts[-1] == 2*491 < 1000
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
            power = (beta/4)**1000*(W*L)**491*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000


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
    assert n < 12800,(i,n,j,len(counts))
    return cell(2*i,2*n)+cell(2*i+1,2*n)


if __name__ == '__main__':
    assert __debug__ and sorted(knots)[::len(knots)-1] == [0,200]
    price()
    checks = []
    for i in range(100):
        checks.extend(cell(i,100))
    print('cells, leaves per contour',len(checks),list(map(sum,zip(*checks,strict=True))))
