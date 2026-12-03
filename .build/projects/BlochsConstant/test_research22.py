import unittest,json,copy
from fractions import Fraction as Q
import envelope22 as e
from distortion22 import check

class Research22Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result=e.certify()
        cls.data=json.loads((e.ROOT/'affine_envelope22.json').read_text())
        cls.planes=[tuple(Q(z[k]) for k in ('e','p','c')) for z in cls.data]
    def test_coverage(self):
        self.assertEqual(self.result['new_moment_cells'],144)
        self.assertEqual(Q(self.result['resolved_fraction']),Q(757964009,960000000))
        self.assertEqual(Q(self.result['remaining_fraction'])+Q(self.result['resolved_fraction']),1)
    def test_coefficient_boxes(self):
        self.assertEqual(len(self.result['coefficient_boxes']),9)
        self.assertTrue(all(x['minimum']>=float(e.TARGET) for x in self.result['coefficient_boxes']))
    def test_no_global_promotion(self):
        with self.assertRaises(AssertionError):e.band_check(self.planes,Q(1),e.CAP,Q(1))
    def test_too_high_intercept_rejected(self):
        d=copy.deepcopy(self.data);d[0]['e']='1'
        with self.assertRaises(AssertionError):e.certify(d)
    def test_negative_dual_rejected(self):
        d=copy.deepcopy(self.data);d[0]['rows'][0][-1]='-1'
        with self.assertRaises(AssertionError):e.certify(d)
    def test_distortion(self):
        x=check();self.assertEqual(x['face_cases'],27)
        self.assertEqual(Q(x['beltrami_upper']),Q(41,250000))
        self.assertLess(Q(x['dilatation_upper']),Q(x['dilatation_decimal_upper']))
if __name__=='__main__':unittest.main()
