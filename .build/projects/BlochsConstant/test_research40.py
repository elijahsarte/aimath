import unittest,json
from fractions import Fraction as Q
import cover40 as c
from tensor40 import check
from verify_build import lower40_audit
class Research40(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1305,15,144,51,248))
        self.assertGreaterEqual(b,c.T)
        d=c.read('joint_refinement40.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records'])),(4,8,8))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_new_duals(self):
        for rec in c.read('joint_refinement40.json')['records']:
            self.assertGreater(c.modulus_lower(rec),c.T)
    def test_tensor(self):
        r=check();self.assertEqual(r['test_difference_checks'],2187);self.assertEqual(r['zero_difference_checks'],243);self.assertEqual(r['weighted_aggregate_checks'],27)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection40 moment_projection40 partition40'.split()
        log="info: 'BlochFresh.global_lower40' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower40_audit(log,registry,{'cover40.py'}))
        self.assertFalse(lower40_audit(log,registry,{'cover39.py'}))
        self.assertFalse(lower40_audit(log.replace('partition40','three_axis_inputs15'),registry,{'cover40.py'}))
        self.assertFalse(lower40_audit('',registry,{'cover40.py'}))
if __name__=='__main__':unittest.main()
