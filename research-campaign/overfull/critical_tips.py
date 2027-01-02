"""Exact necessary inequalities for a heavy pair and a third nontrivial tip."""
for j in range(1,501):
    k=6*j+5
    # A portless vertex outside the pair needs both hubs to have k-1 saturated neighbors.
    assert 2*(k-2)>k+2*j
    # All additional tips have ports, at most 3j such vertices.
    assert 3*j+1+j+j+2<k+1
    # With no edges among additional tips, an extra neighbor forces high hub port count.
    assert 2*(k-j-2)>k+2*j
    # A leaf distinct from both hubs has degree at most j+1.
    assert k-j>j+2
print('500 critical tip endpoint checks passed')
