"""Exact rational deductions, NOT a verifier of the analytic bridge."""
from fractions import Fraction as Q
import json


def factor(q):
    if not 0 < q < 1:
        raise ValueError('puncture ratio outside (0,1)')
    u = (1-q)/(1+q)
    return (1-u*u)*(1+u*u/3+u**4/5+u**6/7)


def check():
    d = Q(577,1000)
    assert 3*d*d < 1
    lower = {}
    for R,n,witness,cap in [(Q('.98'),2,Q('.4555'),Q('.455')),
                             (Q('.97'),1,Q('.473'),Q('.4719'))]:
        p = factor(d/R)
        assert 0 < p < 1
        assert all(Q('.51')*R*p**j > witness > cap for j in range(n+1))
        lower[str(R)] = {'max_punctures':n,'factor_lower':float(p),
                         'strict_radius_limit':float(Q('.51')*R*p**n),
                         'witness_radius':str(witness),'excluded_cap':str(cap)}
    t = Q(165,10**6)
    assert (1+Q(5,3*64))**64 >= 5 # exp(5/3) >= this expression
    gain = Q(674,10**6)*t-(Q(5,3)+Q(3,8))*t*t-Q(9,32)*t**4
    D = Q(55625,10**12)
    A = Q(47186165345268178488,10**20)
    U = Q('0.471861627206')
    old = Q('0.471861651863')
    assert gain > D > 0
    assert A/(1+D) < U < old
    return {'puncture_exclusions':lower, 'signed_shear':{
        't':str(t),'q_upper':'-674/1000000','gain_lower':str(D),
        'exact_gain_lower_approx':float(gain), 'upper_endpoint':str(U),
        'scalar_enclosure_approx':float(A/(1+D)), 'improvement_over_revision10':float(old-U),
        'status':'arithmetic verified; depends on the external signed-shear analytic bridge'}}

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
