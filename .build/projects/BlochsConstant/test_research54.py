import unittest,json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from conditional_cover53 import lower,THRESHOLD
from verify_build import lower54_audit

class Research54(unittest.TestCase):
 def test_difference_energy(self):
  count=0
  for a,b,x,y,u,v in product([Q(1,2),Q(1),Q(2)], [Q(-1,3),Q(0),Q(3,5)], [Q(-2),Q(0),Q(1,3)], [Q(-1),Q(0),Q(2)], [Q(-1),Q(0),Q(3)], [Q(-1,2),Q(0),Q(2,3)]):
   c=(1+b*b)/a
   def E(x,y):return a*x*x+2*b*x*y+c*y*y
   self.assertEqual(E(u-x,v-y)+E(u+x,v+y),2*(E(u,v)+E(x,y)))
   self.assertLessEqual(E(u-x,v-y),2*(E(u,v)+E(x,y)));count+=1
  self.assertEqual(count,729)
 def test_reference_bound(self):
  count=0
  for delta,x,y in product([Q(1,10),Q(1,4),Q(1,2)], [Q(k,10) for k in range(-9,10)], [Q(k,10) for k in range(-9,10)]):
   s=x*x+y*y
   if s<delta*delta:continue
   self.assertEqual((-x/s)**2+(-y/s)**2,1/s)
   self.assertLessEqual(1/s,1/delta**2);count+=1
  self.assertGreater(count,900)
 def test_two_region_majorant(self):
  count=0
  for C,M,delta,eps,J in product([Q(1),Q(3,2),Q(2)], [Q(0),Q(1),Q(9,2)], [Q(1,8),Q(1,4),Q(1,2)], [Q(1,10),Q(1,3),Q(3,4)], [Q(0),Q(1,4),Q(1),Q(4)]):
   major=2*C*(M+1/delta**2)+2*J/eps**2
   self.assertLessEqual(C*M,major)
   self.assertLessEqual(2*(C/delta**2+J/eps**2),major)
   count+=1
  self.assertEqual(count,324)
 def test_new_records(self):
  rs=json.loads(Path('conditional54_data.json').read_text());self.assertEqual(len(rs),33)
  for r in rs:
   self.assertTrue(all(Q(w)>=0 for w in r['lambda']))
   self.assertGreater(lower(r),THRESHOLD)
 def test_promotion(self):
  reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
  names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection54 shifted_projection53 shifted_simple_fiber52'.split()
  log="info: 'BlochFresh.global_lower54' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  allcheck={'replay_radius47.py','replay_radius53.py','replay_radius54.py'}
  self.assertTrue(lower54_audit(log,reg,allcheck))
  for k in allcheck:self.assertFalse(lower54_audit(log,reg,allcheck-{k}))
  self.assertFalse(lower54_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,allcheck))
if __name__=='__main__':unittest.main()
