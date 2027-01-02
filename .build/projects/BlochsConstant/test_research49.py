import unittest,json
from fractions import Fraction as Q
from pathlib import Path
from replay_radius49 import antipodal49,analytic49,T,read,key,anti,parse_cells,corners
from tensor49 import check
from verify_build import lower49_audit

class Research49(unittest.TestCase):
 def test_antipodal(self):
  self.assertGreater(antipodal49(),anti())
  for k in [(Q(0),Q(1,2)),(Q(1,4),Q(1))]:self.assertEqual(analytic49(k),antipodal49())
 def test_delta(self):
  d=read('radius_delta49.json');self.assertEqual(Q(d['target']),T);self.assertEqual(len(d['records']),53)
  keys={k for c in parse_cells(read('radius_cover47_data.json')['certified']) for k in corners(c)}
  self.assertEqual(len({key(r) for r in d['records']}),53);self.assertTrue(all(key(r) in keys for r in d['records']))
 def test_polar(self):
  d=check();self.assertEqual(d['polar_support_checks'],275);self.assertEqual(d['holomorphic_core_checks'],121);self.assertEqual(d['log_enclosure_checks'],3);self.assertGreater(d['jacobian_cancellation_checks'],0)
  self.assertEqual(d['polar_support_checks'],d['zero_support_checks']+d['jacobian_cancellation_checks'])
 def test_promotion(self):
  registry=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_projection49 radius_partition47'.split();log="info: 'BlochFresh.global_lower49' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius49.py'}
  self.assertTrue(lower49_audit(log,registry,both));self.assertFalse(lower49_audit(log,registry,{'replay_radius49.py'}));self.assertFalse(lower49_audit(log,registry,{'replay_radius47.py'}));self.assertFalse(lower49_audit(log.replace('radius_partition47','three_axis_inputs15'),registry,both));self.assertFalse(lower49_audit('',registry,both))
if __name__=='__main__':unittest.main()
