"""Rational endpoint certificate for the strengthened sextic coefficient estimates."""
from fractions import Fraction as Q

A, B = Q(124,25), Q(99,25)
L, U = Q(2,5), B
T = 2/A
R = Q(18,25)
assert 0 < T < R**2 < R < 1
assert (1+T)*(2-U/2)**2 < (R**2-T)*(1-R)**4

# Small reciprocal sums, affine in |t|.
assert B > L
assert (A-2)*T >= 1
assert B-T*(B*(2+L**2/4)+Q(4,3)+L**3/6) > 0

# On each interval, both factors are nonnegative and monotone in opposite directions.
for lo, hi in [(L,Q(2)), (Q(2),U)]:
    assert Q(13,4)-1/lo > 0 and hi <= 4
    assert (Q(13,4)-1/lo)*(4-hi**2/4) > 3*(5-A)

C, D = Q(79,5), Q(48,5)
assert 10 < C and 6 < D
assert (L**3+4)/3 < C
assert 5*L < C
assert Q(3,4)-5/(D-6) < 0
for s in [C/5,Q(4)]:
    assert 3*s**2/4-2-s*(5*s-C)/(D-6) >= Q(16,3)

corners = [C*t*s+D*(1-t*(2+s*s/4))-(2+s*s/4)-t
           for t in (Q(0),Q(3,8)) for s in (Q(0),Q(4))]
assert min(corners) == Q(1,40)
print("Opposite-fiber boundary slack", (R**2-T)*(1-R)**4-(1+T)*(2-U/2)**2)
print("Fourth-row corner margins", corners)
