"""Exact budgets for the first column outside uniform typical lifting."""
from fractions import Fraction as Q
from lifting import D

def budget(a):
    A,B,C,E=[D(4,4-i,a) for i in range(1,5)]
    # Includes the charge for h*psi's complementary coefficient.
    return 4*(2*C+3*E+a+3-B)-A

def check():
    A,B,C,E=[D(4,4-i,1) for i in range(1,5)]
    assert (B+A*Q(1,10))**2>= B**2+Q(C*C,2)+Q(E*E,3)+Q(1,4)
    x=Q(19,10)
    assert 5*x**4+30*x*x+10>=182
    assert -10*x**3+20*x*x-5*x+18<=13
    assert 182-13*4-16>=100
    assert [budget(a) for a in range(1,6)]==[94,184,133,-492,-2593]
    assert sum(budget(a) for a in range(1,5))<0
    for j in range(1,151):
        S=sum((j-a+1)*budget(a) for a in range(1,j+1))
        if j>=5:
            assert S<0
        else:
            assert S-194*j-[0,0,891,0][j-1]<0
    return 150

def inverse(P=12):
    # Composition coefficients of z/(1-az+bz²+cz³+dz⁴+ez⁵),
    # recovered without using the formula under test.
    count=0
    for a in range(-P,P+1):
        for b in range(3):
            for c in (-2,0,2):
                for d in (-3,1,3):
                    for e in (-4,2):
                        q=[1,a,b,c,d,e,0]
                        h=[1]
                        for n in range(1,6):
                            h.append(-sum(q[i]*h[n-i] for i in range(1,n+1)))
                        v=[1]+[0]*6
                        f=[0]*7
                        for k in range(1,6):
                            v=[0]+[sum(h[i]*v[n-i] for i in range(n+1)) for n in range(6)]
                            coef=int(k==1)-f[k]
                            f=[x+coef*y for x,y in zip(f,v)]
                        assert -f[6]==a**5+10*a**3*b+10*a*b**2+10*a*a*c+5*b*c+5*a*d+e
                        count+=1
    return count

if __name__=='__main__':
    print(check(),'offsets,',inverse(),'inverse coefficients')
