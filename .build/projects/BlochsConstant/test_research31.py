import unittest,json
from fractions import Fraction as Q
import cover31 as c
from verify_build import lower31_audit
from distortion31 import check

class Research31(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare();self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1252,18,144,51,242));self.assertGreaterEqual(b,c.T)
    def test_missing_cell(self):
        d=c.read('joint_refinement31.json');d['cells'].pop()
        with self.assertRaises(AssertionError):c.prepare(d)
    def test_odd_constant(self):
        x=c.R*c.R
        self.assertLess(c.odd_constant31(),c.odd_constant())
        for n in (1,3,10,100):
            self.assertLessEqual(Q(32888,10000)/2*x*x+Q(119,75)*x*sum(m*(m+1)*x**m for m in range(2,n+1)),c.odd_constant31())
    def test_distortion(self):
        r=check();self.assertEqual(r['face_cases'],27);self.assertEqual(r['dilatation_upper'],'125023/124977')
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection31 moment_projection31 partition31'.split();log="info: 'BlochFresh.global_lower31' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower31_audit(log,registry,{'cover31.py'}));self.assertFalse(lower31_audit(log,registry,set()));self.assertFalse(lower31_audit(log.replace('partition31','three_axis_inputs15'),registry,{'cover31.py'}));self.assertFalse(lower31_audit('',registry,{'cover31.py'}))
if __name__=='__main__':unittest.main()
