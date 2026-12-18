"""OpenAI Codex. A single anchor for all v near the antipodal edge t=0."""
from inverse_wedge import vertical_factor, fourth_cap, records, point_lower52, R, Q, LIFT
from quadratic_bridge import constants, interval_lower
from angular_sections import tiles, in_strip

WIDTH=Q(3,40)
LEVEL=Q('.449391691068')


def band():
    assert __debug__
    constants()
    plain,_=records()
    a,d=WIDTH,Q(1,2)
    B=point_lower52(plain[a,d],R)
    K=fourth_cap(a,d,d)
    C=vertical_factor(a)
    cutoff=B-a*a*(K*a*a/24+C/8)
    assert LIFT<LEVEL<=cutoff<LEVEL+Q(1,10**12)
    gain=(B-LEVEL)/(a*a)-K*a*a/24
    assert interval_lower(gain,gain,C,2*d)>=0
    assert interval_lower(gain,Q(0),C,1-d)==0
    print('anchor',a,d,'cap in units of 1e-12',cutoff*10**12//1,flush=True)


def audit():
    band()
    covered=[cell for cell in tiles() if cell[1]<=WIDTH]
    print('band coverage',len(covered),'of which interior',
          sum(not in_strip(cell) for cell in covered),flush=True)


if __name__=='__main__':
    audit()
