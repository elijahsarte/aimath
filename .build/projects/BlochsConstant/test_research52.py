import unittest,json
from fractions import Fraction as Q
from pathlib import Path
from conditional52 import replay,THRESHOLD
from shifted52 import certify_shift
from replay_radius52 import T,read,key
from tensor52 import check
from verify_build import lower52_audit
class Research52(unittest.TestCase):
 def test_conditional_coefficients(self):
  x=replay();self.assertEqual(x['checks'],44);self.assertLess(x['coefficient_bounds']['a2']['re'][1],-.9998)
 def test_shifted_boundary(self):
  x=certify_shift();self.assertEqual(x['samples'],256);self.assertGreater(x['minimum_interpolated'],.455)
 def test_cover_records(self):
  d=read('conditional_cover52_data.json');self.assertEqual(Q(d['target']),T);self.assertEqual(Q(d['threshold']),THRESHOLD)
  self.assertEqual(len(d['records']),51);self.assertEqual(len({key(r) for r in d['records']}),51)
 def test_geometry_and_energy(self):
  x=check();self.assertEqual(x['shifted_geometry_checks'],256);self.assertEqual(x['radial_pair_checks'],425);self.assertEqual(x['two_region_domination_checks'],5100)
 def test_promotion(self):
  reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection52 shifted_projection52 shifted_simple_fiber52'.split()
  log="info: 'BlochFresh.global_lower52' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius52.py'}
  self.assertTrue(lower52_audit(log,reg,both));self.assertFalse(lower52_audit(log,reg,{'replay_radius52.py'}));self.assertFalse(lower52_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,both));self.assertFalse(lower52_audit('',reg,both))
if __name__=='__main__':unittest.main()
