import unittest,json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import shifted52 as oldshift
import shifted53 as newshift
import conditional_cover52 as oldcover
import conditional_cover53 as newcover
from replay_radius47 import read
from verify_build import lower53_audit
import joint18 as j

class Research53(unittest.TestCase):
 def test_shifted_threshold(self):
  d=read('shifted_circle52.json');delta=newshift.THRESHOLD-oldshift.THRESHOLD
  self.assertGreater(delta,0)
  # Cost rounding is at most one fixed-point unit worse than exact sensitivity.
  for i in (0,31,64,127,191,255):
   r=d['records'][i];old=oldshift.lower(r,d['extra']);new=newshift.lower(r,d['extra'])
   self.assertEqual(old,Q(r['lower']))
   self.assertLessEqual(abs(old-new-Q(r['lambda'])*delta),Q(1,oldshift.D))
 def test_conditional_threshold(self):
  d=read('conditional_cover52_data.json');delta=newcover.THRESHOLD-oldcover.THRESHOLD
  for r in d['records'][:8]:
   a=oldcover.lower(r);b=newcover.lower(r)
   self.assertLessEqual(abs(b-a-delta*sum(map(Q,r['lambda']))),Q(3,oldcover.D))
 def test_absolute_polar_pair(self):
  checks=0
  for t,r,x,y in product([Q(k,8) for k in range(-8,9)], [Q(1,100),Q(1,8),Q(1,2),Q(9,10)], [Q(-3),Q(0),Q(1,3)], [Q(-2),Q(0),Q(2,3)]):
   a,b=j.unit(t);z=(r*a,r*b);sq=z[0]**2+z[1]**2
   cart=(-z[0]*x-z[1]*y)/sq;polar=-(a*x+b*y)
   self.assertEqual(r*abs(cart),abs(polar));checks+=1
  self.assertEqual(checks,612)
 def test_promotion(self):
  reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
  names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection53 shifted_projection53 shifted_simple_fiber52'.split()
  log="info: 'BlochFresh.global_lower53' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius53.py'}
  self.assertTrue(lower53_audit(log,reg,both));self.assertFalse(lower53_audit(log,reg,{'replay_radius53.py'}));self.assertFalse(lower53_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,both));self.assertFalse(lower53_audit('',reg,both))
if __name__=='__main__':unittest.main()
