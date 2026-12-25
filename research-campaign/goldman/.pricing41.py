"""OpenAI Codex. Joint angle and radius certificate for the half-degree estimate."""
from math import comb, factorial, isqrt
from separated_494 import Q, beta, W, upper_sqrt

S = 10**8
rate = Q(".9995")
cuts = (0, 35, 90, 133, 197, 270, 322, 430, 535, 630, 720, 790, 818, 845, 870, 890, 910, 935, 1000)
rows = [
    (Q("0.965"),Q(228493871,S)),
    (Q("0.925"),Q(227994276,S)),
    (Q("0.8"),Q(234014371,S)),
    (Q("0.67"),Q(245317521,S)),
    (Q("0.56"),Q(265557096,S)),
    (Q("0.48"),Q(293016084,S)),
    (Q("0.4"),Q(333783212,S)),
    (Q("0.32"),Q(415419781,S)),
    (Q("0.25"),Q(550801069,S)),
    (Q("0.195"),Q(759623446,S)),
    (Q("0.15"),Q(1096741841,S)),
    (Q("0.11"),Q(1788985393,S)),
    (Q("0.09"),Q(2484188129,S)),
    (Q("0.08"),Q(3028203792,S)),
    (Q("0.05"),Q(6860469989,S)),
    (Q("0.025"),Q(23790815582,S)),
    (Q("0.01"),Q(129886328833,S)),
    (Q("0.005"),Q(508939970836,S)),
]
alternate = (Q(".72"),Q(240522102,S))
knots = {
   0:(-198, 20, -3, -2),
   5:(4586411, 254855, 9034, -73),
   10:(9173020, 509689, 18070, -144),
   15:(13170092, 989860, 13870, -6774),
   20:(17167164, 1470032, 9670, -13405),
   25:(20553917, 2068772, 25430, -18018),
   30:(23944530, 2672799, 24009, -17794),
   35:(27035998, 3421657, 76882, -19950),
   40:(30131170, 4174709, 116747, -18439),
   45:(32597659, 4854913, 180621, -17885),
   50:(35064116, 5535108, 244495, -17331),
   55:(37186993, 6186951, 311367, -16735),
   60:(39328002, 6874820, 334325, -13699),
   65:(40036623, 6854809, 325477, -13975),
   70:(41837740, 7451801, 388742, -13383),
   75:(42515011, 7486235, 380779, -13628),
   80:(44017388, 7982717, 426579, -13294),
   85:(44849428, 7943894, 454049, -13201),
   90:(45815979, 8458701, 532568, -12521),
   95:(47045099, 8860801, 603945, -11787),
   100:(48406062, 9042853, 582001, -11684),
   105:(49036127, 9434455, 655013, -8881),
   110:(50550657, 9783846, 622218, -7816),
   115:(51057949, 10064701, 680715, -6949),
   120:(51684504, 10272091, 713329, -5802),
   125:(52258544, 10520383, 750729, -6296),
   130:(53458706, 10811091, 754997, -5997),
   135:(54426860, 11074093, 766376, -2899),
   137:(54212253, 11102066, 795760, -3467),
   138:(54022778, 11103306, 804374, -5017),
   139:(54390001, 11158031, 790595, -5859),
   140:(54332545, 11166014, 797401, -6089),
   141:(54841537, 11241659, 782768, -5141),
   142:(55056559, 11292768, 788142, -3590),
   143:(54975559, 11289143, 795007, -4607),
   144:(54657401, 11295453, 821164, -4536),
   145:(54670387, 11305971, 823151, -5062),
   146:(54669781, 11325651, 827155, -5622),
   147:(54846179, 11375187, 828735, -5429),
   148:(55197448, 11431730, 819536, -5090),
   149:(55611642, 11483574, 804711, -4704),
   150:(55926034, 11536266, 800697, -3647),
   151:(55981948, 11545466, 801384, -3540),
   152:(55806631, 11560532, 823641, -2792),
   153:(55552001, 11547496, 838116, -3530),
   154:(55441379, 11577222, 857750, -3010),
   155:(55893626, 11647949, 846850, -2256),
   156:(56209195, 11683837, 834774, -2145),
   157:(56311138, 11716066, 840523, -1335),
   158:(56237872, 11682014, 833548, -2919),
   159:(56373883, 11777811, 864223, 568),
   160:(56372882, 11812070, 879127, 1190),
   161:(56260221, 11801501, 890031, 3370),
   162:(56345648, 11827178, 888170, 1115),
   163:(56487818, 11859161, 892374, 2563),
   164:(56504073, 11871391, 904786, 4059),
   165:(56519712, 11870524, 900106, 2646),
   170:(56833332, 12006628, 917885, 4534),
   175:(56549079, 12002528, 956124, 5004),
   180:(56891607, 12055379, 964649, 5069),
   185:(56837756, 12063842, 973405, 5930),
   190:(57152469, 12180601, 970849, 6891),
   195:(57108245, 12231569, 985380, 6967),
   200:(57529369, 12377378, 1005025, 6399),
}

def ceil(v):
    return -(-v.numerator//v.denominator)


def add(a,b):
    out = [0]*max(len(a),len(b))
    for i,x in enumerate(a): out[i] += x
    for i,x in enumerate(b): out[i] += x
    return out


def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                out[i+j] += x*y
    return out


def norm(B,y,z):
    # Polynomial |S^5 B(w)|^2, y=|Sw|^2, z=2 Re(Sw).
    u,v = [0],[B[-1]]
    for i in range(3,-1,-1):
        u,v = add(v,mul(u,z)), add([B[i]*S**(4-i)],[-x for x in mul(u,y)])
    return add(mul(v,v), mul(u,add(mul(v,z),mul(u,y))))


def positive(f):
    while f[-1]==0 and len(f)>1:f.pop()
    n = len(f)-1
    b = [sum(f[i]*comb(k,i)*factorial(i)*factorial(n-i)
             for i in range(k+1)) for k in range(n+1)]
    def split(b,d):
        if min(b)>0:return 1
        if b[0]<=0 or b[-1]<=0 or not d:return 0
        l,r=[b[0]],[b[-1]]
        while len(b)>1:
            b=[x+y for x,y in zip(b,b[1:])]
            l.append(b[0]);r.append(b[-1])
        x=split([v<<(n-i) for i,v in enumerate(l)],d-1)
        if not x:return 0
        y=split([v<<i for i,v in enumerate(reversed(r))],d-1)
        return x+y if y else 0
    return split(b,12)


def outer(B,M,a,R,H,L):
    # R,H,a are in units of 1/S.
    bound = L**8*M*M*S**18
    def test(y,z):
        f = norm(B,y,z)
        yy = mul(y,y)
        return positive(add([bound.numerator],[-bound.denominator*u for u in mul(f,mul(yy,yy))]))
    def arc(x0,x1):
        return test([a*a+R*R-2*a*x0,-2*a*(x1-x0)],[2*(x0-a),2*(x1-x0)])
    if H >= R:return arc(-R,R)
    low = isqrt(R*R-H*H)
    high = low+1
    x = [-high-a,2*high]
    l = arc(-R,-low)
    if not l:return 0
    g = arc(low,R)
    if not g:return 0
    y = test(add(mul(x,x),[H*H]),mul([2],x))
    return l+g+y if y else 0


def strip(t,R,A):
    b = Q(".35")*t
    d = Q("1.5") if t < Q(".75") else Q("1.25") if t < Q(".85") else Q(1)
    x0 = A*A
    c = upper_sqrt((4-x0)/3*(1+b*b*(x0/4+Q(3,5))))
    h = (2/(d*t*t)+(1-1/d)*R**2/2-x0/2+2*c
         +2*d*(1+b*b*(R**2/4+Q(3,5)/t**2))/(3*t**2))
    v = d*b/(3*t**2)
    assert h > 0
    return ceil((upper_sqrt(h+v*v)-v)*S)


def prices(t):
    q = (1+t)**2/(4*t)
    k = Q('.13')
    options = []
    for d in (2,3,4,5,6,8,10,15,20,30,50):
        # Rational upper bound for log d.
        i,j = 0,4*10**6
        while i+1<j:
            m = (i+j)//2
            if sum(Q(m,10**6)**h/factorial(h) for h in range(24)) > d:j=m
            else:i=m
        y = Q(j,10**6)
        assert sum(y**h/factorial(h) for h in range(24)) > d
        la = q*d+k
        options.append((la,Q(3,2*d)+(q*y+k*(1-Q(1,d)))/la))
    for m in (4,10,17,25,36,50,68,85,100,115,130,150,170,190,210,240,280):
        depth = Q(m,1000)
        yield depth,min(a*depth+b for a,b in options)


bands = {t:list(prices(t)) for t,L in rows+[alternate] if t>Q(1,2)}


def check(B,M,a,delta,t,L):
    R = t+1/t
    A = a-delta
    H = strip(t,R,A)
    def disk(U,h):
        return outer(B,M,int(a*S),ceil((U+delta)*S),h,L)
    if (k:=disk(R,H)):
        return k
    if not A:return 0
    total,U = 0,R
    for depth,angle in bands.get(t,[]):
        h = min(H,ceil(angle*U*S/A))
        k = disk(U,h)
        if not k:return 0
        total += k
        if h==H:return total
        U = R-depth
    k = disk(U,H)
    return total+k if k else 0


def cell(i,n):
    delta = Q(1,n)
    a = Q(2*i+1,n)
    assert (a*S).denominator==1
    j = max(k for k in knots if k <= 100*a)
    h = min(k for k in knots if k > 100*a)
    theta = (100*a-j)/(h-j)
    B = [S]+[round(x+theta*(y-x)) for x,y in zip(knots[j],knots[h],strict=True)]
    r = 1/W
    M = sum(Q(c,S)*(-r)**k for k,c in enumerate(B))-Q(1,100000)
    assert len(B)==5 and M>Q(1,2) and sum(map(abs,B))<2*S
    counts = []
    table = rows if a < Q("1.68") else [*rows[:3],alternate,*rows[4:]]
    for row in table:
        k = check(B,M,a,delta,*row)
        if not k:break
        counts.append(k)
    else:
        from separated_strip import norm_square, positive as oldpositive, plus
        g,_ = norm_square([Q(c,S)for c in B],0,r)
        h = oldpositive(plus(g,[-M*M]))
        if h:return [counts+[h]]
    assert n < 12800,(i,n,j,len(counts))
    return cell(2*i,2*n)+cell(2*i+1,2*n)



def verify_prices():
    # Difference of the cleared sides in the angular estimate.
    left = mul(mul([25,63,25],[1,3]),[2,1,1])
    right = mul([1,1],add(mul([0,200],[2,1,1]),[50,-150,150,-50]))
    f = add(left,[-v for v in right])
    assert f == [0,1,-9,2,139,75] and positive(f[1:]) == 4
    assert cuts[0]==0 and cuts[-1]==1000 and len(cuts)==len(rows)+1
    assert all(a<b for a,b in zip(cuts,cuts[1:]))
    for k,(t,L) in [*enumerate(rows),(3,alternate)]:
        assert 0<t<1 and L>2 and (t+1/t+2)**4 < 10*L**4
        for j in cuts[k:k+2]:
            s = Q(j,1000)
            power = (beta/4)**1000*(W*L)**500*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000

    p = 32600
    a = 1/beta
    assert 0<a<1 and W>1 and W*W/(W*W-1)<4
    assert 4*W**2/(4*W**2-1) < Q("1.11")**2
    for n in range(1,81):
        total = sum(comb(n+j,n-j)*a**(n-j)*(1-a)**(2*j) for j in range(n+1))
        assert total == (1+a**(2*n+1))/(1+a)
    assert (1+a**11)/(1+a)<Q(".712")
    assert Q(22,7)*Q('.712')**2/(8*a*(1-a)) < Q('.96')**4
    assert Q(2*p+1,2*p+2)*Q(p,p+1) > Q('.99')
    assert 2*(1+beta/(2*p))*Q('.96')*Q('1.11')*10 < 22*Q('.99')
    assert 22**4*p**5*rate**(4*p) < 1 and Q(p+1,p)**5*rate**4 < 1
    for p in range(32600,32608):
        q = p//2
        m = (q-1)//4
        assert 1 <= q-4*m <= 4 and q+4*m < p



from math import log, exp
def run(alpha,rate,approx=True):
    global rows,alternate,bands
    def price(t,k):
        z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+((1-s)*log(1-s) if s<1 else 0) for s in [x/1000 for x in cuts[k:k+2]])
        upper=exp((log(rate)-z)/alpha)
        exact=exp((log(rate)-z-(2*alpha-1)*log(t+1/t+2))/(1-alpha))
        return Q(int(min(upper,exact)*S),S)
    rows = [(t,price(t,k)) for k,(t,L)in enumerate(rows)]
    alternate = (alternate[0],price(alternate[0],3))
    print(rows,flush=True)
    for i in range(100):
        try:
            out=cell(i,100)
        except AssertionError as e:
            print(i,e,flush=True)
from sys import argv
run(float(argv[1]),float(argv[2]))