"""Independent exact check of the three critical point count/radial conditions."""
from fractions import Fraction as Q
import json
R=Q(999,1000); TARGET=Q(448503,1000000)
def factor(d):
    u=(1-d/R)/(1+d/R);return (1-u*u)*(1+u*u/3+u**4/5+u**6/7)
def check():
    assert __debug__
    out=[]
    for a,b,e in [(2,1,663),(2,2,748),(0,3,602)]:
        e=Q(e,1000);p=factor(Q(577,1000));q=factor(e)
        assert 0<p<=q<=1
        vals=[Q(51,100)*R*p**i*q**j for i in range(a+1) for j in range(b+1)]
        v=min(vals);assert v>TARGET
        out.append({'inner_max':a,'outer_max':b,'outer_floor':str(e),'minimum':float(v),'witness':str(TARGET)})
    return out
if __name__=='__main__':print(json.dumps(check(),indent=2))
