import unittest
from fractions import Fraction as Q
from pathlib import Path
import feasible11 as f
class FeasibleTests(unittest.TestCase):
    def test_full(self):
        a=f.certify();self.assertEqual(a['inverse']['inverse_radius'],'59/100');self.assertGreater(a['normalization']['minimum_lower'],0)
    def test_infeasible(self):
        with self.assertRaises(ValueError): f.normalize([Q(1),Q(-2)])
    def test_false_radial_ceiling(self):
        with self.assertRaises(ValueError): f.radial_ceiling(Q('.44'))
    def test_wrong_boundary(self):
        with self.assertRaises(ValueError): f.inverse(Q('.62'))
    def test_lean_coefficients(self):
        text=(Path(__file__).resolve().parent/'BlochFresh/FeasiblePrototype11.lean').read_text()
        for j,(a,b) in enumerate(f.P):
            if j>1 and a:
                self.assertIn(('- ' if a<0 else '+ ')+f'({abs(a.numerator)}/{a.denominator} : ℂ)*z^{j}',text)
if __name__=='__main__':unittest.main()
