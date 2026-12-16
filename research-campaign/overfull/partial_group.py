"""Check endpoints of the two-core inequality exactly."""
for q in range(6,10001):
    K=4*q*q*(q-3)
    L=(q+1)*(q*q+3*q-1)
    assert q*q*(q+1)<=L<K
    for k in (L,K):
        assert 4*q*q*(q-2)*k >= (k+q*q)**2
        assert 2*k>=q**3
print("19990 endpoints passed")
