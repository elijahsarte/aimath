"""Boundary-specific interpolation: each edge uses its own curvature enclosure."""
from rotated28 import curvature,cell_lower as old
from angular20 import interval_lower
from adaptive_cover19 import corners
from functools import lru_cache
H=lru_cache(maxsize=20000)(curvature)
def cell_lower(c,p):
 a,b,d,e=c;x,y,z,w=[p[k] for k in corners(c)]
 # interpolate along fixed-v edges before using the full v-curvature.
 lo=interval_lower(x,z,H((a,b,d,d),0),b-a)
 hi=interval_lower(y,w,H((a,b,e,e),0),b-a)
 vt=interval_lower(lo,hi,H(c,1),e-d)
 lo=interval_lower(x,y,H((a,a,d,e),1),e-d)
 hi=interval_lower(z,w,H((b,b,d,e),1),e-d)
 tv=interval_lower(lo,hi,H(c,0),b-a)
 return max(vt,tv,old(c,p))
