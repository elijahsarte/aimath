import unittest,json
from fractions import Fraction as Q
import cover38 as c
from tensor38 import check
from verify_build import lower38_audit
class Research38(unittest.TestCase):
    def test_bisection(self):
        self.assertEqual(c.CHILDREN[0][1],c.CHILDREN[1][0])
        self.assertEqual(c.CHILDREN[0][0],c.PARENT[0])
        self.assertEqual(c.CHILDREN[1][1],c.PARENT[1])
        with self.assertRaises(AssertionError):c.verify_partition([c.PARENT],c.CHILDREN[:1],[])
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1282,15,144,51,244))
        self.assertGreaterEqual(b,c.T)
    def test_new_corner(self):
        rec=c.read('joint_refinement38.json')['records'];self.assertEqual(len(rec),1)
        self.assertEqual(c.key(rec[0]),(Q(1,1000),Q(3,5)))
        self.assertGreater(c.modulus_lower(rec[0]),c.T)
    def test_tensor(self):
        r=check();self.assertEqual(r['mixed_checks'],2187);self.assertEqual(r['weighted_forcing_checks'],2187);self.assertEqual(r['weak_error_checks'],2187);self.assertEqual(r['zero_energy_cases'],243)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection38 moment_projection38 partition38'.split()
        log="info: 'BlochFresh.global_lower38' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower38_audit(log,registry,{'cover38.py'}))
        self.assertFalse(lower38_audit(log,registry,{'cover37.py'}))
        self.assertFalse(lower38_audit(log.replace('partition38','three_axis_inputs15'),registry,{'cover38.py'}))
        self.assertFalse(lower38_audit('',registry,{'cover38.py'}))
if __name__=='__main__':unittest.main()
