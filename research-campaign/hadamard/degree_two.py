"""Energy and degree-sum obstructions in maximum degree two at order 23."""
from collections import Counter
n=23
def states(degrees,m):
    # Track energy h, total U and degree moment P.
    old={(0,0,0)}
    for d in degrees:
        vals=[z for z in range(-5,7) if (z-d-m)%2==0]
        old={(h+2*z*z-z,U+z,P+d*z)
             for h,U,P in old for z in vals if h+2*z*z-z<=m}
    return [(h,U,P) for h,U,P in old if (m-h)%4==0]
def check():
    left=[]
    nums=Counter()
    for m in range(1,n):
        for k in range(min(m,n-m)+1):
            # 2k degree-one vertices
            d=[0]*(n-m-k)+[1]*(2*k)+[2]*(m-k)
            assert len(d)==n and sum(d)==2*m
            nums['profiles']+=1
            for h,U,P in states(d,m):
                nums['states']+=1
                t=4*U-n
                w=n*(n+8*h)-t*t
                beta=16*(n*sum(i*i for i in d)-4*m*m)
                H=16*n*(n+8*m)-beta
                assert H>0 and w>=0
                # sqrt(n) b^T r = 4(4P-2m-2mt/n)
                moment=4*((4*P-2*m)*n-2*m*t)
                if w*H+(16*n*t-moment)**2>=16*n*n*H:
                    left.append((m,k,h,U,P))
    assert nums=={"profiles":154,"states":340} and not left
    print(nums,len(left),left[:30])
if __name__=='__main__':
    check()
