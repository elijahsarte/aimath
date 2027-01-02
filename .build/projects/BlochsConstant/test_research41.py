import unittest,json
from fractions import Fraction as Q
import cover41 as c
from tensor41 import check
from verify_build import lower41_audit
from fast_dual41 import point_lower,sample,residual_penalty
from fast_dual37 import point_lower as old_lower
class Research41(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1313,15,144,51,250))
        self.assertGreater(b,c.T)
        d=c.read('joint_refinement41.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records'])),(8,16,14))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_antipodal(self):
        a=c.read('antipodal41.json');self.assertGreater(point_lower(a),Q('.44853786'))
        self.assertGreater(point_lower(a),point_lower(c.read('joint_refinement30.json')['antipodal']))
        for rec in c.read('joint_refinement41.json')['records']:
            self.assertGreaterEqual(point_lower(rec),old_lower(rec))
            self.assertGreater(point_lower(rec),c.T)
        with self.assertRaises(AssertionError):sample(400,0,1,0,1,320)
    def test_tensor(self):
        r=check();self.assertEqual(r['mixed_domination_checks'],2187);self.assertEqual(r['forcing_domination_checks'],2187);self.assertEqual(r['zero_test_checks'],243)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection41 moment_projection41 partition41'.split()
        log="info: 'BlochFresh.global_lower41' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower41_audit(log,registry,{'cover41.py'}))
        self.assertFalse(lower41_audit(log,registry,{'cover40.py'}))
        self.assertFalse(lower41_audit(log.replace('partition41','three_axis_inputs15'),registry,{'cover41.py'}))
        self.assertFalse(lower41_audit('',registry,{'cover41.py'}))
if __name__=='__main__':unittest.main()
