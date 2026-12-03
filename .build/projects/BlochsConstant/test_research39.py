import unittest,json
from fractions import Fraction as Q
import cover39 as c
from tensor39 import check
from verify_build import lower39_audit
class Research39(unittest.TestCase):
    def test_parseval(self):
        self.assertEqual(c.parseval_constant(),Q(550314390987,10**12))
        self.assertEqual(c.point_s((Q(0),Q(1,2))),1)
        self.assertEqual(c.point_s((Q(1,2),Q(1))),1)
        self.assertLess(c.parseval_constant(),c.odd_constant36()/2)
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1301,15,144,51,245))
        self.assertGreaterEqual(b,c.T)
        d=c.read('joint_refinement39.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records'])),(19,38,25))
    def test_tensor(self):
        r=check();self.assertEqual(r['weak_residual_decompositions'],2187);self.assertEqual(r['zero_residual_cases'],243)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection39 moment_projection39 partition39'.split()
        log="info: 'BlochFresh.global_lower39' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower39_audit(log,registry,{'cover39.py'}))
        self.assertFalse(lower39_audit(log,registry,{'cover38.py'}))
        self.assertFalse(lower39_audit(log.replace('partition39','three_axis_inputs15'),registry,{'cover39.py'}))
        self.assertFalse(lower39_audit('',registry,{'cover39.py'}))
if __name__=='__main__':unittest.main()
