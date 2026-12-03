"""Independent exact-rational cross-check. Not a substitute for Lean or paper proofs."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
A = Q(47186165345268178488, 10**20)
q = Q(337, 10**6)
old = Q(471861652113, 10**12)
L = Q(448312701892, 10**12)
assert (4*(L-Q(153,10000)))**2 < 3
assert (1+Q(695,1000)/256)**256 > 2
assert (1+Q(393,100)/512)**512 > 50

def check(name, t, c, d, endpoint):
    assert 0 < t <= Q(1,10000)
    assert q*t-c*t*t >= d > 0
    assert A/(1+d) < endpoint < old
    with localcontext() as ctx:
        ctx.prec = 45
        num = lambda a: Decimal(a.numerator)/Decimal(a.denominator)
        print(name, 'PASS exact rational arithmetic')
        print('  shear =',num(t),'  coefficient =',num(c))
        print('  exponential gain at least',num(d),'  cap <',num(endpoint))
        print('  enclosure via reciprocal:',num(A/(1+d)))
        print('  endpoint improvement:',num(old-endpoint))

t=Q(18,10**6)
check('Conservative',t,Q(9)+Q(3,8)+Q(9,32)*t*t,Q(3028499999,10**18),Q(471861652024,10**12))
t=Q(199,10**7)
check('Refined',t,Q(18,5)+Q(1,16)+Q(393,100)+(Q(1,2)+8010*t)*Q(695,1000)+Q(3,8)+Q(9,32)*t*t,Q(3369605949,10**18),Q(471861651863,10**12))
print('These are arithmetic checks relative to the cited analytic and interval premises.')
