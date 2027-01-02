import unittest,json
from fractions import Fraction as Q
import cover44 as c
from tensor44 import check
from verify_build import lower44_audit
from fast_dual41 import point_lower
class Research44(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1328,15,144,51,250))
        self.assertGreater(b,c.T)
        d=c.read('joint_refinement44.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records']),len(d['replacements'])),(3,6,3,31))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_new_duals(self):
        d=c.read('joint_refinement44.json')
        for r in d['records']:self.assertGreater(point_lower(r),c.T)
        k=(Q(29,128),Q(99999,100000));r=next(r for r in d['replacements'] if c.key(r)==k)
        prior=c.records36()
        for n in (38,39,40,41,42,43):
            prior.update({c.key(q):q for q in c.read(f'joint_refinement{n}.json')['records']})
        old=[prior[k]]+[q for n in (42,43) for q in c.read(f'joint_refinement{n}.json')['replacements'] if c.key(q)==k]
        self.assertGreater(point_lower(r),max(map(point_lower,old)))
    def test_tensor(self):
        r=check();self.assertEqual((r['actual_pair_checks'],r['actual_energy_checks'],r['actual_split_checks'],r['zero_test_checks']),(2187,243,2187,243))
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection44 moment_projection44 partition44'.split()
        log="info: 'BlochFresh.global_lower44' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower44_audit(log,registry,{'cover44.py'}))
        self.assertFalse(lower44_audit(log,registry,{'cover43.py'}))
        self.assertFalse(lower44_audit(log.replace('partition44','three_axis_inputs15'),registry,{'cover44.py'}))
        self.assertFalse(lower44_audit('',registry,{'cover44.py'}))
if __name__=='__main__':unittest.main()
