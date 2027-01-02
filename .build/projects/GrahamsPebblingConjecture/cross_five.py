"""Check extreme residuals after extracting every delivery of cost at most five."""
count=0
for a in range(2,27):
    for b in range(2,27):
        n=a+b+2
        if n<8: continue
        for d in range(min(a//2,b)+1):
         for h in range(a//2-d+1):
            for pairs in range((b-h-d)//2+1):
                l=d+pairs
                for z in (0,max(0,4*l-1),4*l,4*l+6*h-1,4*l+6*h+7):
                    if z<0: continue
                    p=min(l,z//4)
                    q=min(h,(z-4*p)//6)
                    k=p+q+(z-4*p-6*q)//8
                    assert z+2*l+h<=max(n-1+5*k,8*k+7),(a,b,h,l,z,k)
                    count+=1
print(count)
for m in range(7,10001):
    assert 4*m-7+min(4*m-7,3*m)==7*(m-1)
