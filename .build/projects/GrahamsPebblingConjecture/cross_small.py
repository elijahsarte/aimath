"""Exact small-layer inequalities for the sharp order-eight threshold."""
for m in [2,3]:
    for n in range(6-m,51):
        for b in range(m+1):
            assert max(n,2*(m-b))+b>=4
            for a in range(n+1):
                for p in range(8):
                    for d in range(m+b+1,8):
                        if p+d<a+b+2: continue
                        tokens=m+p+(d-m-b)//2
                        if m==2:
                            assert n-a+tokens>=4
                        else:
                            assert tokens>=4 or a<n
print('small-layer checks passed')
