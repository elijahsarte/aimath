"""OpenAI Codex. Exact constants for the angular star comparison."""
from fractions import Fraction as Q

def check():
    radius=Q(1,4)
    h=Q(31,100)
    assert (h-radius)**2>=Q(2,3)*radius**4/(1-radius**2)
    x=h/(1-radius)
    assert 0<x<1 and 2*x/(1-x)<=2
    a=Q(1,128)
    defect=(2+2*4**4*a*a/(1-16*a*a))*(1+a)**2/4
    assert 1-defect>=Q(1,3)
    leakage=2*(a*(1+a)/(1-a)**3-a)
    assert a-leakage>=Q(1,256)
    c=Q(2,3)*a/256
    assert c==Q(1,49152)
    return 1-defect,a-leakage,c

if __name__=='__main__':
    assert __debug__
    print(check())
