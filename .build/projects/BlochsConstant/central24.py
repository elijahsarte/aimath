"""Exact central disk, logarithm and all-face estimates for the revised shear parameter."""
from fractions import Fraction as Q
from three_shear15 import geometry,AG,K,SHAPE,S
import json
T=Q(182,10**6);R=Q(23,100);LOG=Q(59,40);GAIN=Q(183,10**9);UPPER=Q('0.471861567103')
def check():
    assert __debug__
    # C^2=(5+3sqrt(3))/2; C-sqrt(C^2-1) >= R iff C <= (1+R^2)/(2R).
    assert S(1)<=S(Q(5,2),Q(3,2))<=S(((1+R*R)/(2*R))**2)
    assert (1+LOG/256)**256>=1/R
    g=geometry(T);gain=Q(2022,10**6)*T-(K*LOG+SHAPE)*T*T
    assert gain>=GAIN>0 and AG/(1+GAIN)<UPPER<Q('0.471861575124')
    return {**g,'central_radius':str(R),'log_upper':str(LOG),'t':str(T),'gain':str(GAIN),'gain_exact':str(gain),'upper_candidate':str(UPPER),'scalar_enclosure':float(AG/(1+GAIN))}
if __name__=='__main__':print(json.dumps(check(),indent=2))
