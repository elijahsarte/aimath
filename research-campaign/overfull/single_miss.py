"""Boundary checks for the single-miss fan improvement."""
for q in range(2,10001):
    s = q+3
    r = q*(q+3)-1
    k = (q+1)*r
    assert s*q-q+q-1 == r
    assert (s+1)*q-q > r
    assert (q+r)*(q+r+1)+2*s*(q+1)-k*(q+3) == q**3+3*q*q-q+9
    assert k <= 2*(q+r)*(q+r+1)
    assert s*(q-1)-q-1 >= q
print('9999 single-miss boundary checks')
