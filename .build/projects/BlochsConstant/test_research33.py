import unittest,json
import cover33 as c
from tensor33 import check
from verify_build import lower33_audit

class Research33(unittest.TestCase):
    def test_tight_low_band(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1272,16,144,51,242))
        self.assertLessEqual(max(c.moment_bounds(x)[1] for x in l),c.LOW_CAP**2)
        self.assertGreaterEqual(b,c.T)
    def test_partition_rejects_missing_cell(self):
        d=c.read('joint_refinement32.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_tensor(self):
        r=check();self.assertEqual(r['face_cases'],27);self.assertEqual(r['vector_checks'],675)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection33 moment_projection33 partition33'.split()
        log="info: 'BlochFresh.global_lower33' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower33_audit(log,registry,{'cover33.py'}))
        self.assertFalse(lower33_audit(log,registry,{'cover32.py'}))
        self.assertFalse(lower33_audit(log.replace('partition33','three_axis_inputs15'),registry,{'cover33.py'}))
        self.assertFalse(lower33_audit('',registry,{'cover33.py'}))
if __name__=='__main__':unittest.main()
