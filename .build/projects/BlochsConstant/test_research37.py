import unittest,json
from fractions import Fraction as Q
import cover37 as c
from fast_dual21 import point_lower as old_lower
from fast_dual37 import point_lower as new_lower
from tensor37 import check
from verify_build import lower37_audit
class Research37(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1281,15,144,51,244))
        self.assertGreaterEqual(b,c.T)
    def test_residual_and_endpoint(self):
        rec=c.read('joint_refinement30.json')['antipodal'];a=new_lower(rec)
        self.assertGreater(a,old_lower(rec))
        self.assertEqual(c.endpoint_lower((Q(0),Q(1,2)),Q(0),a),a)
        self.assertEqual(c.endpoint_lower((Q(1,3),Q(1)),Q(0),a),a)
        self.assertEqual(c.endpoint_lower((Q(1,3),Q(1,2)),Q(0),a),0)
        for r in c.read('frontier36.json')['records']:
            self.assertGreaterEqual(new_lower(r),old_lower(r))
    def test_tensor(self):
        r=check();self.assertEqual(r['weighted_saturation_checks'],243);self.assertEqual(r['conformal_matrix_checks'],80);self.assertGreater(r['identity_support_checks'],0)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection37 moment_projection37 partition37'.split()
        log="info: 'BlochFresh.global_lower37' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower37_audit(log,registry,{'cover37.py'}))
        self.assertFalse(lower37_audit(log,registry,{'cover36.py'}))
        self.assertFalse(lower37_audit(log.replace('partition37','three_axis_inputs15'),registry,{'cover37.py'}))
        self.assertFalse(lower37_audit('',registry,{'cover37.py'}))
if __name__=='__main__':unittest.main()
