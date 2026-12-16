"""Component imbalance and saturated matching budgets."""
from itertools import product
for n in range(1,18):
    for bits in product(range(2),repeat=n+1):
        if any(not (x or y) for x,y in zip(bits,bits[1:])): continue
        delta=sum((-1)**i*x*y for i,(x,y) in enumerate(zip(bits,bits[1:])))
        assert abs(delta)<=1
        endpoint=((2*bits[0]-1)+(-1)**(n-1)*(2*bits[-1]-1))
        assert 2*delta==endpoint
print('signed alternating path identity through seventeen edges passed')
