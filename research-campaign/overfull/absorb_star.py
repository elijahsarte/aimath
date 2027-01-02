"""Integer endpoints of the heavy pair absorption argument."""
for j in range(1,1001):
    K=5*j+5
    assert K-j>3 and K-j>j+1
    for r in range(1,j+1):
        if r*(r-1)>3*j: break
        assert K-r>3 and K-r>r+1
    for extra in range(j):
        assert j-1-extra>=0
print("absorption bounds through deficit 1000")
