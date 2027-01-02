import unittest,json,copy
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import joint18 as j
from fast_dual19 import point_lower as old_lower,D
from fast_dual21 import point_lower,selected_row
from cover21 import certify,moment_cell,moment_bounds
from moment21 import certify as moment_certify
from shear_glue21 import check as glue_check
ROOT=Path(__file__).resolve().parent

class Research21Tests(unittest.TestCase):
    def test_outward_cost_rounding(self):
        data=json.loads((ROOT/'joint_extension21.json').read_text())['records']
        for r in data:
            a,b=old_lower(r),point_lower(r)
            self.assertTrue(0<=a-b<=Q(len(r['dual']),D))
    def test_bad_dual(self):
        r=json.loads((ROOT/'joint_extension21.json').read_text())['records'][0]
        r=copy.deepcopy(r);r['dual'][0][1]='-1'
        with self.assertRaises(AssertionError):point_lower(r)
    def test_moment_identity(self):
        for t,v in product([Q(0),Q(1,4),Q(1,2),Q(3,5)],[Q(0),Q(1,5),Q(1)]):
            u,p=j.triple(t,v)
            def mom(k):
                x=(Q(0),Q(0))
                for a,w in zip(u,p):
                    z=(Q(1),Q(0))
                    for _ in range(k):z=j.mul(z,a)
                    x=j.add(x,j.scale(z,w))
                return x
            s=sum(z*z for z in mom(2));n=sum(z*z for z in mom(3))
            self.assertEqual(s,1-8*t*t*(1-t*t)*(1-v*v)/((1+t*t)**2*(1+t*t*v*v)))
            self.assertEqual(n,(1-s)**2)
    def test_boundary_strips(self):
        self.assertTrue(moment_cell((Q(0),Q(1,250),Q(0),Q(1))))
        # The simple analytic bound covers this whole strip, independent of interval dependency.
        self.assertTrue(moment_cell((Q(0),Q(3,5),Q(99999,100000),Q(1))))
        self.assertFalse(moment_cell((Q(1,4),Q(1,2),Q(1,4),Q(1,2))))
    def test_exact_coefficients(self):
        d=moment_certify();self.assertGreater(d['near_limit'],.448507)
        self.assertGreater(d['low_moment_limit'],.448503);self.assertGreater(d['high_moment_limit'],.448503)
    def test_partition(self):
        r=certify();self.assertEqual(r['lp_cells'],365);self.assertEqual(Q(r['resolved_fraction'])+Q(r['remaining_fraction']),1)
        self.assertGreater(Q(r['resolved_fraction']),Q(667,960))
    def test_reject_wrong_partition(self):
        d=json.loads((ROOT/'joint_extension21.json').read_text());d['cells'].append(d['cells'][0])
        with self.assertRaises(AssertionError):certify(d)
    def test_gluing(self):
        r=glue_check();self.assertEqual(r['edge_compatibility_cases'],81);self.assertEqual(r['closed_face_cycles'],27)
        self.assertGreater(r['incompatible_other_sign_pairs'],0)

if __name__=='__main__':unittest.main()
