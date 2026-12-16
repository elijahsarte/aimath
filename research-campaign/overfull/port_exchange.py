"""Budget checks for the concentration exchange and gap-one matching."""
count=0
for K in range(7,501):
    for M in range(K-2,K+1):
        assert M>3
        for N in range(K-M+1):
            assert (M-1)**2+(N+1)**2<M*M+N*N
            assert (M-1)**2<M*M
    assert 2*(K-3)>K
    for s in range(3,K//3+1):
        assert K-s-1+3*(s-1)>K
        count+=1
    for i in range(4,K-1,2):
        assert i*(i-1)//2+K<=K*(i//2)
print(count,'matching endpoints and odd-set budgets through K=500')
