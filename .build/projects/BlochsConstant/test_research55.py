import unittest,json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from verify_build import lower55_audit,lower54_audit
from replay_radius54 import T,T55

class Research55(unittest.TestCase):
 def test_quotient_cancellation(self):
  count=0
  for x,y,a,b,c,d in product([Q(-1,4),Q(0),Q(1,3)],repeat=6):
   if x==y==0:continue
   # Q(z)=a+ib+(c+id)z; K(z)=zQ(z).
   u,v=a+c*x-d*y,b+c*y+d*x
   if u==v==0:continue
   p,q=x*u-y*v,x*v+y*u
   self.assertEqual(p*p+q*q,(x*x+y*y)*(u*u+v*v))
   # Gradient of the regular scalar -log |Q|.
   gx,gy=-(u*c+v*d)/(u*u+v*v),(u*d-v*c)/(u*u+v*v)
   self.assertEqual(gx*gx+gy*gy,(c*c+d*d)/(u*u+v*v));count+=1
  self.assertGreater(count,500)
 def test_inverse_separation(self):
  count=0
  for a,b,delta,x,y in product([Q(1,2),Q(1),Q(2)], [Q(-1,3),Q(0),Q(1,3)], [Q(1,8),Q(1,4),Q(1,2)], [Q(-1,2),Q(0),Q(1,2)], [Q(-1,2),Q(0),Q(1,2)]):
   s=x*x+y*y
   if s<delta*delta:continue
   u,v=a*x-b*y,b*x+a*y
   # For the linear factor chart epsilon=a*delta is conservative.
   self.assertGreaterEqual(u*u+v*v,(a*delta)**2);count+=1
  self.assertGreater(count,150)
 def test_named_promotion(self):
  reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
  names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection55 shifted_projection53 shifted_simple_fiber52'.split()
  log="info: 'BlochFresh.global_lower55' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  check={'replay_radius47.py','replay_radius53.py','replay_radius54.py'}
  self.assertTrue(lower55_audit(log,reg,check))
  self.assertFalse(lower54_audit(log,reg,check))
  for k in check:self.assertFalse(lower55_audit(log,reg,check-{k}))
  self.assertFalse(lower55_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,check))
  self.assertGreater(T55,T)
  self.assertEqual(reg['BlochFresh.radius_projection55']['checker'],reg['BlochFresh.radius_projection54']['checker'])
if __name__=='__main__':unittest.main()
