"""Twice the middle-edge charge for an r by s rectangle with k edges in a row."""
from fractions import Fraction as F
from itertools import product

def charge(r,s,k):
    return 2+F(2*(s-k),k+1)+(r-1)*(2*s-k) if k else 2*r*s

for r,s in product(range(3,41),repeat=2):
    for k in range(s+1):
        w=charge(r,s,k)
        assert w >= 2+(r-1)*s
        assert (w==2+(r-1)*s)==(k==s)
# Double each vertex of K4,4, put its edges on the opposite side.
N=[{4*i+j for j in range(4)} for i in range(4)]
N+=[{4*i+j for i in range(4)} for j in range(4)]
N=N+N
assert all(len(R)==4 for R in N)
assert all(sum(y in R for R in N)==4 for y in range(16))
from itertools import combinations
for A,B,C in combinations(N,3):
    assert not any(len({i,j,k})==3 for i,j,k in product(A&B,B&C,C&A))
print('weighted rectangles through 40 and sharp 16 by 16 example passed')
