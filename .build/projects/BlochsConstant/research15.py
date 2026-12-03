"""Exact regional moment minima and Blaschke triple-zero scalar bound."""
from fractions import Fraction as Q
import json

def triple_bound(s=Q('.775'),d=Q('.577'),e=Q('.5797')):
    assert 0<d<=e<s<1
    m=1-s*s;P=(e/s)**3; assert P>=m
    D=P/m-m/P;w=s/e-e/s;W=s/d-d/s
    delta=(D+3*(W-w))/w
    v=(s/e)**2-(e/s)**2;V=(s/d)**2-(d/s)**2
    assert 0<w<=W and 0<v<=V and delta>=0
    return (D+(v*(delta**2+2*delta)+3*(V-v))/2+D**2/2)/s**2

def moment_min(A):
    E=Q('.496164');p=Q('.050938');k=Q('.0092164')*Q('3.2888')
    assert 0<=A<=1
    return E-k-(p*A)**2/(4*k)

def check():
    b=triple_bound();assert b<Q('.7')
    rows=[]
    for A,r in [(Q('.7'),Q('.4553')),(Q('.5'),Q('.4605'))]:
        val=moment_min(A);assert val>r
        rows.append({'a2_cap':str(A),'witness_radius':str(r),'strict_limit':float(val)})
    return {'moment_regions':rows,'three_critical_points_radius':'5797/10000','a2_upper':float(b),'excluded_cap':'91/200'}
if __name__=='__main__':print(json.dumps(check(),indent=2))
