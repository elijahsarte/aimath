"""Rational endpoints for the first-coefficient refinement with one extra root."""
from fractions import Fraction as Q

a=Q(57,100)
R=Q(23,25)
m=Q(5,2)
assert 0<a/2<R<1
assert 4*a-1>1
assert (4*a-1-m*a/2)*(1+a/2)>1-a/2
assert (1+R)**8 < (1-R**2)*(1+(8-m)*R)**4
print('Both convex comparisons passed for 57/(100p) <= r <= 23/25')
