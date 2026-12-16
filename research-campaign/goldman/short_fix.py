"""Short-offset constants valid through delta=1/10."""
from fractions import Fraction as Q

delta=Q(1,10)
assert Q(1,3)<(Q(68,100)-delta)**2
assert 2*(2*(1-Q(68,200)))**(-3)<1
assert Q(1,8)<(Q(46,100)-delta)**2
assert 2*(2*(1-Q(46,200)))**(-2)<1
assert 4<10*(1-Q(68,200))**2
print('All three short-offset comparisons passed')
