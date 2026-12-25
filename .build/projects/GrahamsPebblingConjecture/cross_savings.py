"""Max-plus convolution for the new rooted multiple-demand estimate."""
def loss(n,k):
    return max(7*k+n-1,8*k+7)
for n in range(8,61):
    for k in range(64):
        assert loss(n,k)==8*k+n-1-min(n-8,k)
        if k:
            assert loss(n,k)==max(loss(n,k-1)+7,8*k+7)
        assert max(loss(n,i)+loss(n,k-i) for i in range(k+1))==loss(n,k)+n-1
for m in range(1,251):
    for g in range(1,101):
        x=max((7*(m-1)+g)//(g+1),(7*(m-1)-(m+g-1)+g-1)//g)
        def ok(y):
            return y*g+min(y,m+g-1)>=7*(m-1)
        assert ok(x) and not ok(x-1)
print('3392 convolutions and 25000 ratio endpoints passed')
