import unittest,json
from fractions import Fraction as Q
from pathlib import Path
from replay_radius51 import T,read,key,parse_cells,corners
from blend51 import blend
from ellipsoid50 import point_lower50
from slack51 import check,localization
from verify_build import lower51_audit
from radius_cover47 import R
class Research51(unittest.TestCase):
 def test_recombination(self):
  r=next(x['record'] for x in read('radius_delta49.json')['frontier'] if Q(x['radius'])==R)
  m=blend(r,r,Q(1,3));self.assertEqual(key(m),key(r))
  self.assertEqual(sum(Q(w) for _,w in m['dual']),sum(Q(w) for _,w in r['dual']))
  self.assertEqual(m,blend(r,r,Q(0)))
  # Duplicate row merging reduces the fixed-point rounding allowance here.
  self.assertGreaterEqual(point_lower50(m,R),point_lower50(r,R))
  self.assertLess(point_lower50(m,R)-point_lower50(r,R),Q(1,10**18))
 def test_records(self):
  d=read('radius_delta51.json');self.assertEqual(Q(d['target']),T);self.assertEqual(len(d['records']),78)
  self.assertEqual(len({key(r) for r in d['records']}),78)
  self.assertTrue(all(Q(w)>=0 for r in d['records'] for i,w in r['dual']))
 def test_pinning_and_acl(self):
  x=check();self.assertEqual(x['sample_rows'],156);self.assertEqual(x['radius_under_1_over_100'],4)
  self.assertEqual(x['tangent_checks'],756);self.assertEqual(x['slack_checks'],81);self.assertEqual(x['piecewise_acl_checks'],48)
  self.assertLess(Q(x['tightest_radius']),Q('.007002'))
 def test_promotion(self):
  reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_projection51 radius_partition47'.split();log="info: 'BlochFresh.global_lower51' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius51.py'}
  self.assertTrue(lower51_audit(log,reg,both));self.assertFalse(lower51_audit(log,reg,{'replay_radius51.py'}));self.assertFalse(lower51_audit(log,reg,{'replay_radius47.py'}));self.assertFalse(lower51_audit(log.replace('radius_partition47','three_axis_inputs15'),reg,both));self.assertFalse(lower51_audit('',reg,both))
if __name__=='__main__':unittest.main()
