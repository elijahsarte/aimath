"""Rational circle checks for a prototype found in the relaxed a2=-1, a3=0 LP.
Only standard-library exact arithmetic in the verifier; not a global bound.
"""
from fractions import Fraction as Q
from contour_certificate import add, sub, mul, sq, val, normalized_tail
from pathlib import Path
import json

# Rounded primitive coefficients, not asserted to be feasible Bloch coefficients.
COEFF = {1: Q(1), 3: -Q(1,3), 5: Q('-1.00123943'), 7: Q('-0.03481392'),
 9: Q('-0.88141357'), 11: Q('0.33208070'), 13: Q('-0.47600154'),
 15: Q('0.05682594'), 17: Q('-0.40793588'), 19: Q('0.70825142'),
 21: Q('-0.27692122'), 23: Q('-0.37128990'), 25: Q('0.01320002'),
 27: Q('0.88974819'), 29: Q('-1.00814574')}
P=[(COEFF.get(j,Q(0)),Q(0)) for j in range(30)]
DP=[(j*P[j][0],Q(0)) for j in range(1,len(P))]
A=(Q(0),-Q(92,1000)); C=(Q(0),-Q(142,1000)); S=Q(568,1000)
RHO=Q(66,100); T=Q(7,10); E=Q(1,1000); R=Q(46,100)
# Every coefficient of degrees 3 through 29 can vary by this complex modulus.
CELL=Q(1,2000)
D=(Q(2),Q(0)); DER_BOUND=Q(193,100); BOUNDARY=Q(462,1000)

def arc_point(t, quadrant):
    den=1+t*t; q=((1-t*t)/den,2*t/den)
    for _ in range(quadrant): q=(-q[1],q[0])
    return add(A,(S*q[0],S*q[1]))

def certify(radius=R, error=E, cell=CELL):
    # From the elementary Cauchy coefficient estimate used in contour_certificate,
    # including every omitted coefficient, not just the even/real coefficients.
    tail=normalized_tail(29,T)
    total=cell*sum(T**j for j in range(3,30))+tail
    assert total <= error, 'coefficient/tail error exceeds allowance'
    assert S+abs(A[1]) == RHO < T < 1
    assert radius+error <= BOUNDARY and DER_BOUND+error/(T-RHO) < D[0]
    lip=sum(j*abs(P[j][0])*RHO**(j-1) for j in range(1,len(P)))
    lipd=sum(j*(j-1)*abs(P[j][0])*RHO**(j-2) for j in range(2,len(P)))
    # The four rational arcs cover the circle. Speed <= 2*S, hence each
    # interval's midpoint covers its whole arc with distance <= S*(b-a).
    # Polynomial and derivative Lipschitz bounds apply on the enclosing disk.
    checked=0; rejected=0; depthmax=0
    for quadrant in range(4):
        pending=[(Q(0),Q(1),0)]
        while pending:
            a,b,depth=pending.pop(); z=arc_point((a+b)/2,quadrant); delta=S*(b-a)
            lo=BOUNDARY+lip*delta; hi=DER_BOUND-lipd*delta
            if hi>=0 and sq(sub(val(P,z),C))>=lo*lo and sq(sub(val(DP,z),D))<=hi*hi:
                checked+=1; depthmax=max(depthmax,depth); continue
            rejected+=1
            assert depth<18, 'could not certify full arc'
            mid=(a+b)/2; pending.extend([(a,mid,depth+1),(mid,b,depth+1)])
    assert radius>error and sq(sub(val(P,A),C)) < (radius-error)**2
    return {'radius':str(radius),'coefficient_radius':str(cell), 'value_error_bound':float(total),
        'tail_bound':float(tail),'arc_intervals':checked,'subdivisions':rejected,'max_depth':depthmax,
        'boundary_lower':str(BOUNDARY),'derivative_disk_upper':str(DER_BOUND),
        'combined_derivative_error':str(DER_BOUND+error/(T-RHO)),
        'centered_radial_value':float(val(P,(Q('0.581522'),Q(0)))[0])}

if __name__=='__main__':
    result=certify(); print(json.dumps(result,indent=2))
    for kw in ({'radius':Q('0.462')},{'cell':Q('0.002')}):
        try: certify(**kw)
        except AssertionError: pass
        else: raise AssertionError('unsafe certificate accepted')
    print('PASS: exact rational regional certificate; two invalid certificates rejected.')
    print('Not a global bound, nor a proof that this relaxed coefficient cell is occupied.')
