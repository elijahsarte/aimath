"""Exact negative result for the old coefficient cell and paper-derived scalar bound."""
from fractions import Fraction as Q
from regional_certificate09 import DP, CELL, val

def check():
    r=Q(83,100)
    v=val(DP,(Q(0),r))
    assert v[1]==0
    perturbation=CELL*sum(j*r**(j-1) for j in range(3,30))
    # Cauchy coefficient bound |a_k| <= (34/25)(k+2) for the derivative.
    tail=Q(34,25)*r**29*(31-30*r)/(1-r)**2
    cap=1/(1-r*r)
    lower=abs(v[0])-perturbation-tail
    assert lower > Q(354,100) > cap
    t=Q(199,10**7)
    d=Q(337,10**6)*t-(Q(18,5)+Q(1,16)+Q(393,100)+(Q(1,2)+8010*t)*Q(695,1000)+Q(3,8))*t*t-Q(9,32)*t**4
    ag=Q(47186165345268178488,10**20)
    assert d>=Q(3369605949,10**18) and ag/(1+d)<Q(471861651863,10**12)
    return {'old_coefficient_cell_excluded':True,'derivative_lower':float(lower),'normalized_cap':float(cap),'contradiction_margin':float(lower-cap),'paper_derived_upper': '0.471861651863','scalar_upper_enclosure_approx':float(ag/(1+d))}

if __name__=='__main__':
    import json
    print(json.dumps(check(),indent=2))
