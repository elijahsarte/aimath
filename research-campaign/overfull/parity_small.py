"""Critical endpoint checks for the revised core choice."""
checked=0
for k in range(8,151):
    for D in range(k):
        for C in range(k-D):
            second=D>C or (D==C and D>=2)
            h=(k-C-D)//2+(C if second else D)
            if h<1+(C if second else D): continue
            r=k-1-h
            assert r>=h-1 and r>=2
            assert h+1<=r or h*(h-1)//2+2>=k or k==9
            if second:
                assert 2*r+D>=k
            else:
                K=k-2*r+C
                assert K<=r+1
                assert K-2<r and k-K+2>k-r
            checked+=1
print(checked,'budgets')
