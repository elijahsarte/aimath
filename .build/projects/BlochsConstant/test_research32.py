import unittest,json
import cover32 as c
from verify_build import lower32_audit
from tensor32 import check

class Research32(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare();self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1272,16,144,51,242));self.assertGreaterEqual(b,c.T)
    def test_missing_cell(self):
        d=c.read('joint_refinement32.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_tensor(self):
        r=check();self.assertEqual(r['matrix_pairs'],162);self.assertEqual(r['exact_tensor_equalities'],486)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection32 moment_projection32 partition32'.split();log="info: 'BlochFresh.global_lower32' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower32_audit(log,registry,{'cover32.py'}));self.assertFalse(lower32_audit(log,registry,set()));self.assertFalse(lower32_audit(log.replace('partition32','three_axis_inputs15'),registry,{'cover32.py'}));self.assertFalse(lower32_audit('',registry,{'cover32.py'}))
if __name__=='__main__':unittest.main()
