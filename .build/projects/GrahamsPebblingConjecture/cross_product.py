"""Check exact breakpoints on both sides of the product ratio."""
for c in (4,8):
    for m in range(1,501):
        for gap in range(1,51):
            n=c+((c-1)*(m-1)+gap-1)//gap
            p=m+gap
            assert c*(p-1)+(n-1)*m<n*p
            assert c*(p-1)+(n-2)*m>=(n-1)*p
print('50000 sharp integer ratio breakpoints passed')
