import unittest,json
from fractions import Fraction as Q
import cover43 as c
from tensor43 import check
from verify_build import lower43_audit
from edge43 import cell_lower
from fast_dual41 import point_lower
class Research43(unittest.TestCase):
    def test_partition(self):
        g,h,l,r,s,n,a,b=c.prepare()
        self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1325,15,144,51,250))
        self.assertGreater(b,c.T)
        d=c.read('joint_refinement43.json');self.assertEqual((len(d['parents']),len(d['children']),len(d['records']),len(d['replacements'])),(2,4,2,113))
        with self.assertRaises(AssertionError):c.verify_partition([tuple(map(Q,p[1])) for p in d['parents']],c.parse_cells(d['children'])[:-1],[])
    def test_antipodal_and_edges(self):
        a=point_lower(c.read('antipodal43.json'));self.assertGreater(a,Q('.44853859'))
        self.assertGreater(a,point_lower(c.read('antipodal41.json')))
        cell=tuple(map(Q,['33/80','17/40','99999/100000','1']))
        vals={k:a for k in c.corners(cell)}
        self.assertGreaterEqual(cell_lower(cell,vals),c.rotated(cell,vals))
        for r in c.read('joint_refinement43.json')['records']:self.assertGreater(point_lower(r),c.T)
    def test_tensor(self):
        r=check();self.assertEqual(r['chain_checks'],2187);self.assertEqual(r['gradient_split_checks'],2187);self.assertEqual(r['zero_direction_checks'],243)
    def test_promotion(self):
        registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection43 moment_projection43 partition43'.split()
        log="info: 'BlochFresh.global_lower43' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        self.assertTrue(lower43_audit(log,registry,{'cover43.py'}))
        self.assertFalse(lower43_audit(log,registry,{'cover42.py'}))
        self.assertFalse(lower43_audit(log.replace('partition43','three_axis_inputs15'),registry,{'cover43.py'}))
        self.assertFalse(lower43_audit('',registry,{'cover43.py'}))
if __name__=='__main__':unittest.main()
