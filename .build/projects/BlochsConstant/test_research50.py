import unittest,json
from fractions import Fraction as Q
from pathlib import Path
from replay_radius50 import T,read,key,parse_cells,corners,verify_partition
from ellipsoid50 import majorant,penalty
from tensor50 import check
from verify_build import lower50_audit
class Research50(unittest.TestCase):
 def test_majorants(self):
  self.assertEqual(majorant([Q(3)],Q(1),[Q(1)],[Q(1)],Q(1)),3)
  self.assertEqual(majorant([Q(1)],Q(1),[Q(1)],[Q(1)],Q(1)),Q(5,4))
  import radius_dual47 as rd
  for e in ([0]*(rd.j.N-1),[10**12 if k%7==0 else k for k in range(rd.j.N-1)]):
   self.assertLessEqual(penalty(e),rd.residual_penalty(e))
 def test_subdivision(self):
  d=read('radius_delta50.json');self.assertEqual(Q(d['target']),T)
  a=parse_cells(d['parents']);b=parse_cells(d['children']);self.assertEqual(len(a),13);self.assertEqual(len(b),26);verify_partition(a,b,[])
  self.assertEqual(len(d['records']),34);self.assertEqual(len({key(r) for r in d['records']}),34)
 def test_exact_weak(self):
  d=check();self.assertEqual(d['cap_majorants']+d['interior_majorants'],540);self.assertEqual(d['joint_budget_checks'],768);self.assertEqual(d['ray_pairing_checks'],3888);self.assertEqual(d['weak_radial_integral_checks'],972)
 def test_promotion(self):
  registry=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_projection50 radius_partition47'.split();log="info: 'BlochFresh.global_lower50' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius50.py'}
  self.assertTrue(lower50_audit(log,registry,both));self.assertFalse(lower50_audit(log,registry,{'replay_radius50.py'}));self.assertFalse(lower50_audit(log,registry,{'replay_radius47.py'}));self.assertFalse(lower50_audit(log.replace('radius_partition47','three_axis_inputs15'),registry,both));self.assertFalse(lower50_audit('',registry,both))
if __name__=='__main__':unittest.main()
