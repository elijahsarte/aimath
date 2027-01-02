import unittest,json
from fractions import Fraction as Q
from radius_cover47 import constants,anti,read,R,prepare,old_records
from radius_dual47 import point_lower
from replay_radius47 import sparse,parse_cells,verify_partition,lean_cells
from tensor47 import check
from verify_build import lower47_audit
from pathlib import Path
class Research47(unittest.TestCase):
 def test_radius_frontier(self):
  d=read('radius_frontier47.json');self.assertEqual(len(d),7)
  for z in d:self.assertEqual(point_lower(z['record'],Q(z['radius'])),Q(z['lower']))
  self.assertGreater(anti(),Q('.44855179'));self.assertEqual(R,Q('.59'))
 def test_constants(self):
  a,b=constants();self.assertLessEqual(a,.84);self.assertLessEqual(b,3.45)
 def test_partition_and_sparse(self):
  d=read('radius_cover47_data.json');p=parse_cells(d['parents']);c=parse_cells(d['children']);verify_partition(p,c,[])
  with self.assertRaises(AssertionError):verify_partition(p,c[:-1],[])
  self.assertEqual((len(d['certified']),len(d['uncovered']),len(d['records'])),(1499,0,1021))
  r=d['records'][0];self.assertEqual(point_lower(r,R),point_lower(sparse(r),R))
  self.assertIn(lean_cells(parse_cells(d['certified'])),Path('BlochFresh/VariableRadius47.lean').read_text())
 def test_tensor(self):
  d=check();self.assertEqual((d['face_cases'],d['conformal_matrix_checks'],d['support_checks'],d['zero_forcing_checks'],d['nonconformal_pairings']),(27,120,321,243,1944))
 def test_promotion(self):
  registry=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_projection47 radius_partition47'.split();log="info: 'BlochFresh.global_lower47' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  self.assertTrue(lower47_audit(log,registry,{'replay_radius47.py'}));self.assertFalse(lower47_audit(log,registry,{'cover46.py'}));self.assertFalse(lower47_audit(log.replace('radius_partition47','three_axis_inputs15'),registry,{'replay_radius47.py'}));self.assertFalse(lower47_audit('',registry,{'replay_radius47.py'}))
if __name__=='__main__':unittest.main()
