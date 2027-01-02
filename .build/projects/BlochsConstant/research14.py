"""Exact arithmetic for revision 14; analytic bridges remain external."""
from fractions import Fraction as Q
from research13 import factor
import json


def check():
    t = Q(279,10**6)
    # Existing log(5) <= 5/3 theorem; rotational averaging halves it.
    gain = Q(674,10**6)*t-(Q(5,6)+Q(3,8))*t*t-Q(9,32)*t**4
    D = Q(93988,10**12)
    A = Q(47186165345268178488,10**20)
    upper = Q('0.471861609104')
    assert gain > D > 0
    assert A/(1+D) < upper < Q('0.471861627206')
    rows = []
    R, d = Q('.99'), Q('.577')
    for m,n,e,witness in [(2,1,Q('.8'),Q('.4551')), (2,2,Q('.85'),Q('.45501'))]:
        x,y = factor(d/R),factor(e/R)
        assert 0 < x < 1 and 0 < y < 1
        assert all(Q('.51')*R*x**i*y**j > witness > Q('.455')
                   for i in range(m+1) for j in range(n+1))
        rows.append({'inner_max':m,'outer_max':n,'outer_floor':str(e),
                     'radius':str(R),'witness':str(witness),
                     'strict_limit':float(Q('.51')*R*x**m*y**n)})
    return {'upper_candidate':'0.471861609104','gain':str(D),
            'exact_upper_enclosure':float(A/(1+D)),
            'improvement_vs_13':float(Q('.471861627206')-upper),
            'weighted_puncture_exclusions':rows}

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
