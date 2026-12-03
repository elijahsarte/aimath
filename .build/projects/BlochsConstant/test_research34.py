import unittest,json
import cover34 as c
from tensor34 import check
from verify_build import lower34_audit
class Research34(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1278,15,144,51,244))
        self.assertGreaterEqual(b,c.T)
    def test_partition_rejects_missing(self):
        d=c.read('joint_refinement34.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_sharp(self):
        r=check();self.assertEqual(r['vector_checks'],675);self.assertEqual(r['sharp_diagonal_cases'],5)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection34 moment_projection34 partition34'.split()
        log="info: 'BlochFresh.global_lower34' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower34_audit(log,registry,{'cover34.py'}))
        self.assertFalse(lower34_audit(log,registry,{'cover33.py'}))
        self.assertFalse(lower34_audit(log.replace('partition34','three_axis_inputs15'),registry,{'cover34.py'}))
        self.assertFalse(lower34_audit('',registry,{'cover34.py'}))
if __name__=='__main__':unittest.main()
