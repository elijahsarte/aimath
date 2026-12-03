"""Exact arithmetic regressions for the two-region polar integrability estimate."""
from fractions import Fraction as Q
from itertools import product
from shifted52 import A0,S,C0,Q0,GRID,geometry
import joint18 as j

def check():
    radial=domination=geometry_checks=0
    for t in [Q(k,8) for k in range(-8,9)]:
        a,b=j.unit(t);assert a*a+b*b==1
        for x,y in product([Q(-3),Q(-1,2),Q(0),Q(1,3),Q(2)],repeat=2):
            E=x*x+y*y;v=abs(a*x+b*y);assert v<=(1+E)/2;radial+=1
            for d,r in product([Q(1,10),Q(1,4),Q(1,2)],[Q(1,100),Q(1,8),Q(1,2),Q(9,10)]):
                M=E if r<d else Q(0)
                assert v<=(1+M)/2+r*E/d;domination+=1
    for i in range(4*GRID):
        u,z=geometry(i);assert u[0]**2+u[1]**2==1
        assert j.add(A0,j.scale(u,S))==z
        assert z[0]**2+z[1]**2<=Q0**2;geometry_checks+=1
    assert j.unit(Q(0))==(1,0) and j.unit(Q(1))==(0,1)
    assert abs(A0[1])+S<1 and Q(91,200)>Q(89711,200000)
    return {'radial_pair_checks':radial,'two_region_domination_checks':domination,'shifted_geometry_checks':geometry_checks}
if __name__=='__main__':print(check())
