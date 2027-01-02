import unittest,json
from fractions import Fraction as Q
from copy import deepcopy
import cover30 as c
from verify_build import lower30_audit

class Research30(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare();self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1242,19,144,51,241));self.assertGreaterEqual(b,c.T)
    def test_missing_cell(self):
        d=c.read('joint_refinement30.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_wrong_antipodal(self):
        d=c.read('joint_refinement30.json');d['antipodal']['t']='1/10'
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_odd_constant(self):
        # Exact finite sums lie below the positive infinite geometric derivative sum.
        x=c.R*c.R
        for n in (1,3,10,100):
            self.assertLess(Q(17,10)*x*sum(m*(m+1)*x**m for m in range(1,n+1)),c.odd_constant())
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection30 moment_projection30 partition30'.split();log="info: 'BlochFresh.global_lower30' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower30_audit(log,registry,{'cover30.py'}));self.assertFalse(lower30_audit(log,registry,set()));self.assertFalse(lower30_audit(log.replace('partition30','three_axis_inputs15'),registry,{'cover30.py'}));self.assertFalse(lower30_audit('',registry,{'cover30.py'}))
if __name__=='__main__':unittest.main()
