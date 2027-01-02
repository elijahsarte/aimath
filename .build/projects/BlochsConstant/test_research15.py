import unittest
from fractions import Fraction as Q
from radial15 import verify,certify,ROOT
from research15 import check as check_lower,triple_bound,moment_min
from three_shear15 import check as check_upper,geometry,S,T
import json

class Revision15(unittest.TestCase):
    def test_rational_radial(self):
        self.assertEqual(certify()['dual_rows'],25)
    def test_bad_dual(self):
        data=json.loads((ROOT/'radial_dual15.json').read_text());data['rows'][0][-1]='-1'
        with self.assertRaises(AssertionError):verify(data)
    def test_too_high_radial(self):
        with self.assertRaises(AssertionError):verify(target=Q('.46'))
    def test_moment_and_triple(self):
        self.assertEqual(len(check_lower()['moment_regions']),2)
        self.assertGreater(triple_bound(e=Q('.58')),Q('.7'))
        self.assertLess(moment_min(Q('.8')),Q('.455'))
    def test_three_axis(self):
        self.assertEqual(check_upper()['face_cases'],27)
    def test_energy_too_small(self):
        with self.assertRaises(AssertionError):geometry(k=Q(299,100))
    def test_shape_too_small(self):
        with self.assertRaises(AssertionError):geometry(shape=Q(112,100))
    def test_quadratic_field_order(self):
        self.assertLess(S(0),S(-1,1));self.assertLess(S(1,-1),S(0))
        self.assertLess(S(0),S(2,-1));self.assertLess(S(-2,1),S(0))
        self.assertEqual((S(0,1)**2-3).sign(),0)
