"""Exact bivariate interpolation minorants, using independent edge curvature.
Each coefficient enclosure uses only rational arithmetic; subdivision preserves
its polynomial exactly by de Casteljau. No new analytic point samples needed.
"""
from fractions import Fraction as Q
from curvature45 import curvature
from adaptive_cover19 import corners

def coefficients(c,p,reverse=False):
 a,b,d,e=c;x,y,z,w=[p[k] for k in corners(c)]
 if reverse:
  x,y,z,w=x,z,y,w
  l=curvature((a,a,d,e),1)*(e-d)**2/4
  h=curvature((b,b,d,e),1)*(e-d)**2/4
  m=curvature(c,0)*(b-a)**2/4
 else:
  l=curvature((a,b,d,d),0)*(b-a)**2/4
  h=curvature((a,b,e,e),0)*(b-a)**2/4
  m=curvature(c,1)*(e-d)**2/4
 return tuple(tuple((1-u)*(1-v)*x+(1-u)*v*y+u*(1-v)*z+u*v*w - (l*(1-v)+h*v if i==1 else 0) - (m if j==1 else 0)
   for j,v in enumerate((Q(0),Q(1,2),Q(1)))) for i,u in enumerate((Q(0),Q(1,2),Q(1))))
def split_axis(B,axis):
 if axis==1:B=tuple(zip(*B))
 a,b,c=B;ab=tuple((x+y)/2 for x,y in zip(a,b));bc=tuple((x+y)/2 for x,y in zip(b,c));mid=tuple((x+y)/2 for x,y in zip(ab,bc));L=(a,ab,mid);R=(mid,bc,c)
 if axis==1:L,R=tuple(zip(*L)),tuple(zip(*R))
 return L,R

def lower(B,depth=4):
 lo=min(map(min,B));hi=min(B[0][0],B[0][2],B[2][0],B[2][2])
 if depth==0 or lo==hi:return lo
 # Split the direction with larger degree-two second differences.
 dx=max(abs(B[0][j]-2*B[1][j]+B[2][j]) for j in range(3));dy=max(abs(B[i][0]-2*B[i][1]+B[i][2]) for i in range(3))
 return min(lower(C,depth-1) for C in split_axis(B,int(dy>dx)))

def cell_lower46(c,p,depth=6):
 return max(lower(coefficients(c,p),depth),lower(coefficients(c,p,True),depth))
