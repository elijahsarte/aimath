import unittest,json
from fractions import Fraction as Q
import cover45 as c
from tensor45 import check
from verify_build import lower45_audit
from fast_dual41 import point_lower
from curvature45 import constants45
class Research45(unittest.TestCase):
    def test_partition(self):
        g,l,r,n,a=c.prepare()
        self.assertEqual((sum(map(len,g)),len(g[-2]),len(l),len(r),n),(1353,15,144,51,251))
        d=c.read('joint_refinement45.json')
        self.assertEqual((len(d['parents']),len(d['children']),len(d['records']),len(d['replacements'])),(10,20,10,75))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_curvature(self):
        p1,p2=constants45();self.assertLess(p1,Q('.823'));self.assertLess(p2,Q('3.351'))
        for r in c.read('joint_refinement45.json')['records']:self.assertGreater(point_lower(r),c.T)
    def test_tensor(self):
        r=check();self.assertEqual((r['actual_correction_derivative_checks'],r['inverse_energy_checks'],r['weak_residual_checks'],r['zero_test_checks']),(19683,243,19683,2187))
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection45 moment_projection45 partition45'.split()
        log="info: 'BlochFresh.global_lower45' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower45_audit(log,registry,{'cover45.py'}))
        self.assertFalse(lower45_audit(log,registry,{'cover44.py'}))
        self.assertFalse(lower45_audit(log.replace('partition45','three_axis_inputs15'),registry,{'cover45.py'}))
        self.assertFalse(lower45_audit('',registry,{'cover45.py'}))
if __name__=='__main__':unittest.main()
