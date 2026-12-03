import unittest,json
import cover35 as c
from tensor35 import check
from verify_build import lower35_audit
class Research35(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1281,15,144,51,244))
        self.assertGreaterEqual(b,c.T)
    def test_partition_rejects_missing(self):
        d=c.read('joint_refinement35.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_forcing(self):
        r=check();self.assertEqual(r['inverse_norm_checks'],243);self.assertEqual(r['completion_checks'],2187)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection35 moment_projection35 partition35'.split()
        log="info: 'BlochFresh.global_lower35' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower35_audit(log,registry,{'cover35.py'}))
        self.assertFalse(lower35_audit(log,registry,{'cover34.py'}))
        self.assertFalse(lower35_audit(log.replace('partition35','three_axis_inputs15'),registry,{'cover35.py'}))
        self.assertFalse(lower35_audit('',registry,{'cover35.py'}))
if __name__=='__main__':unittest.main()
