import unittest,json
from fractions import Fraction as Q
import cover36 as c
from tensor36 import check
from verify_build import lower36_audit
class Research36(unittest.TestCase):
    def test_complete_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1281,15,144,51,244))
        self.assertGreaterEqual(b,c.T)
        self.assertLess(c.odd_constant36(),c.odd_constant31())
    def test_frontier_is_partial(self):
        f=c.read('frontier36.json'); self.assertEqual(Q(f['target']),Q('.448514'))
        self.assertEqual(len(f['uncovered']),6);self.assertEqual(len(f['cells']),8)
        self.assertEqual(len(f['records']),8)
    def test_pullback(self):
        r=check();self.assertEqual(r['pullback_pair_checks'],2187);self.assertEqual(r['weak_subtraction_checks'],19683)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection36 moment_projection36 partition36'.split()
        log="info: 'BlochFresh.global_lower36' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower36_audit(log,registry,{'cover36.py'}))
        self.assertFalse(lower36_audit(log,registry,{'cover35.py'}))
        self.assertFalse(lower36_audit(log.replace('partition36','three_axis_inputs15'),registry,{'cover36.py'}))
        self.assertFalse(lower36_audit('',registry,{'cover36.py'}))
if __name__=='__main__':unittest.main()
