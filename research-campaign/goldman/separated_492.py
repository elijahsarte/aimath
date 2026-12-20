"""OpenAI Codex. Sharpen the strip and adapt one of eighteen contours."""
from math import isqrt, comb
from separated_strip import (Q, factorial, positive, plus, scale, mul,
                             norm_square, norm_param, beta, W)

r = 1/W
cuts = (0, 35, 90, 133, 197, 240, 322, 430, 535, 630, 720, 790,
        818, 845, 870, 890, 910, 935, 984)
rows = [tuple(map(Q, row.split())) for row in (
    '0.9999 2.00021 2.315882 0',
    '0.88 2.05379 2.337022 0.5',
    '0.8 2.07049 2.378655 0.38',
    '0.67 2.17084 2.495460 0.22',
    '0.56 2.34933 2.704829 0.12',
    '0.48 2.56511 2.950823 0.07',
    '0.4 2.90076 3.412410 0.04',
    '0.32 3.44526 4.262152 0.02',
    '0.25 4.25008 5.677126 0.01',
    '0.195 5.32323 7.870497 0',
    '0.15 6.81668 11.431462 0',
    '0.11 9.20092 18.795743 0',
    '0.09 11.20120 26.239499 0',
    '0.08 12.58001 32.088878 0',
    '0.05 20.05001 73.671314 0',
    '0.025 40.02501 260.696540 0',
    '0.01 100.01001 1463.105438 0',
    '0.005 200.00501 5861.687971 0',
)]
alternate = tuple(map(Q, ".83 2.06026 2.355101 .42".split()))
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
    132: (56120905, 12700395, 1072359, -4893),
    134: (56234997, 12824548, 1119274, 200),
    136: (56576802, 12923307, 1111527, -4878),
    138: (56819069, 13018917, 1125805, -4080),
    140: (57113059, 13102072, 1127491, -3715),
    142: (57382251, 13163577, 1126147, -3305),
    144: (57630512, 13207379, 1121676, -3047),
    146: (58035036, 13310249, 1132652, 360),
    148: (58026975, 13274623, 1124492, 253),
    150: (57833790, 13268005, 1162530, 173),
    152: (58085400, 13408998, 1197287, 3096),
    154: (58294722, 13477436, 1192953, 2233),
    156: (58579308, 13609666, 1216391, 5316),
    158: (58937524, 13666102, 1195612, 3933),
    160: (58879040, 13630350, 1203630, 4249),
    162: (59224985, 13632312, 1182694, 9071),
    164: (59130773, 13725828, 1235204, 8144),
    165: (59551842, 13889053, 1233254, 7870),
    166: (59252357, 13614275, 1194992, 8911),
    168: (59834068, 13872027, 1219449, 8020),
    170: (60109868, 14006633, 1229862, 8232),
    175: (60388992, 14125288, 1254624, 10151),
    180: (60668116, 14243943, 1279387, 12070),
    184: (60048684, 14011665, 1284911, 12583),
    187: (60372334, 14150838, 1307086, 13827),
    189: (60888846, 14366854, 1318452, 13430),
    190: (60955622, 14388772, 1320073, 13500),
    191: (61020514, 14409669, 1321503, 13576),
    192: (61078423, 14428161, 1323127, 13655),
    193: (61059743, 14399523, 1318127, 13655),
    Q("193.3"): (61022140, 14342216, 1298682, 12716),
    Q("193.6"): (60906742, 14265854, 1285266, 12246),
    194: (60511054, 14059764, 1257700, 10718),
    196: (61122787, 14252451, 1275876, 13491),
    198: (61103883, 14220020, 1286702, 13749),
    200: (61152240, 14098175, 1220940, 12843),
}


def price():
    rate, p = Q('.9995'), 31000
    assert 0 < r < 1 and r*W == 1
    a = 1/beta
    for n in range(1,81):
        total = sum(comb(n+j,n-j)*a**(n-j)*(1-a)**(2*j) for j in range(n+1))
        assert total == (1+a**(2*n+1))/(1+a)
    assert (1+a**11)/(1+a) < Q(".712")
    assert 4*W**2/(4*W**2-1) < Q("1.11")**2
    assert all(L>2 for t,R,L,m in rows+[alternate])
    assert 0 < a < 1 and W**2/(W**2-1) < 4
    assert Q(22,7)*Q('.712')**2/(8*a*(1-a)) < Q('.96')**4
    assert all((R+2)**3 < Q('5.25')*L**3 for t,R,L,m in rows+[alternate])
    assert Q(2*p+1,2*(p+1))*Q(p,p+1) > Q('.99')
    assert 2*(1+beta/(2*p))*Q('.96')*Q('1.11')*Q('5.25') < 12*Q('.99')
    assert 12**4*p**5*rate**(4*p) < 1
    assert Q(p+1,p)**5 * rate**4 < 1
    assert cuts[0] == 0 and cuts[-1] == 2*492 < 1000
    assert len(cuts) == len(rows)+1 and all(i < j for i,j in zip(cuts,cuts[1:]))
    for k,(t,R,L,m) in [*enumerate(rows),(2,alternate)]:
        assert 0 < t < 1 and R > 1/t
        if t == Q('.9999'):
            assert R > 2/t
        else:
            assert R**2 > 1/t**2+2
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
            power = (beta/4)**1000*(W*L)**492*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000


def check(B, M, a, delta, t, R, L):
    R += delta
    x0 = (a-delta)**2
    rad = (4-x0)/3
    den = 10**8
    up = Q(isqrt(int(rad*den**2))+1,den)
    assert 0 <= x0 <= 4 and up > 0 and up**2 >= rad
    H = Q(8,3)/t**2-x0/2+2*up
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
    j = max(k for k in knots if k <= 100*a)
    h = min(k for k in knots if k > 100*a)
    theta = (100*a-j)/(h-j)
    B = [1]+[Q(round(x+theta*(y-x)),10**8)
             for x,y in zip(knots[j],knots[h],strict=True)]
    M = sum(c*(-r)**k for k,c in enumerate(B))-Q(1,100000)
    assert len(B)==5 and M>Q(1,2) and sum(map(abs,B))<2
    counts = []
    for idx,row in enumerate(rows):
        if idx == 2 and a >= Q("1.57"):
            row = alternate
        k = check(B,M,a,Q(1,n),*row[:3])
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
    assert len(checks) == 154 and sum(map(sum,checks)) == 4919
    print('cells, leaves per contour',len(checks),list(map(sum,zip(*checks,strict=True))))
