import unittest,json
from fractions import Fraction as Q
import cover46 as c
from bernstein46 import coefficients,split_axis,lower
from joint_parseval46 import lower as parity
from tensor46 import check
from verify_build import lower46_audit
class Research46(unittest.TestCase):
 def test_partition(self):
  g,l,r,n,a=c.prepare();self.assertEqual((sum(map(len,g)),len(l),len(r)),(1354,144,51))
  d=c.read('joint_refinement46.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['replacements'])),(1,2,16))
  with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
 def test_bernstein(self):
  B=((Q(1),Q(2),Q(3)),(Q(2),Q(-1),Q(2)),(Q(3),Q(2),Q(1)))
  for axis in (0,1):
   L,R=split_axis(B,axis);self.assertGreaterEqual(min(min(map(min,L)),min(map(min,R))),-1)
   self.assertEqual(L[-1] if axis==0 else tuple(x[-1] for x in L),R[0] if axis==0 else tuple(x[0] for x in R))
  self.assertGreater(lower(B,4),-1)
 def test_parity(self):
  a=c.prepare()[-1];self.assertEqual(parity(Q(0),Q(1,2),a),a)
  k=(Q(17,160),Q(99999,100000));self.assertGreaterEqual(parity(*k,a),a-c.odd_penalty(*k))
  for r in c.read('joint_refinement46.json')['replacements']:self.assertGreater(c.residual_lower41(r),c.T)
 def test_tensor(self):
  r=check();self.assertEqual((r['trace_checks'],r['support_checks'],r['zero_support_checks'],r['pair_checks']),(27,321,81,2187))
 def test_promotion(self):
  registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection46 moment_projection46 partition46'.split();log="info: 'BlochFresh.global_lower46' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  self.assertTrue(lower46_audit(log,registry,{'cover46.py'}));self.assertFalse(lower46_audit(log,registry,{'cover45.py'}));self.assertFalse(lower46_audit(log.replace('partition46','three_axis_inputs15'),registry,{'cover46.py'}));self.assertFalse(lower46_audit('',registry,{'cover46.py'}))
if __name__=='__main__':unittest.main()
