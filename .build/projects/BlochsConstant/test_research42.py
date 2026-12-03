import unittest,json
from fractions import Fraction as Q
import cover42 as c
from tensor42 import check
from verify_build import lower42_audit
from odd42 import odd_penalty
from fast_dual41 import point_lower
class Research42(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1323,15,144,51,250))
        self.assertGreater(b,c.T)
        d=c.read('joint_refinement42.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records']),len(d['replacements'])),(9,19,11,82))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_odd_and_duals(self):
        self.assertLess(odd_penalty(Q(0),Q(0)),Q('0.0000001'))
        for k in [(Q(1,100),Q(19,20)),(Q(1,200),Q(9,10))]:
            self.assertLess(odd_penalty(*k),c.parseval_constant()*(1-c.point_s(k)))
        d=c.read('joint_refinement42.json')
        for rec in d['records']:
            self.assertGreater(point_lower(rec),c.T)
    def test_tensor(self):
        r=check();self.assertEqual(r['transport_subtraction_checks'],19683);self.assertEqual(r['test_energy_checks'],243);self.assertEqual(r['zero_test_checks'],2187)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection42 moment_projection42 partition42'.split()
        log="info: 'BlochFresh.global_lower42' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower42_audit(log,registry,{'cover42.py'}))
        self.assertFalse(lower42_audit(log,registry,{'cover41.py'}))
        self.assertFalse(lower42_audit(log.replace('partition42','three_axis_inputs15'),registry,{'cover42.py'}))
        self.assertFalse(lower42_audit('',registry,{'cover42.py'}))
if __name__=='__main__':unittest.main()
