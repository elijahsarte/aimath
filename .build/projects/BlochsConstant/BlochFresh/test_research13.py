import unittest
from fractions import Fraction as Q
from research13 import check, factor
class Research13Tests(unittest.TestCase):
    def test_upper(self):
        data=check()['signed_shear']
        self.assertEqual(Q(data['upper_endpoint']),Q('.471861627206'))
        self.assertGreater(data['improvement_over_revision10'],2.4e-8)
    def test_lower(self):
        data=check()['puncture_exclusions']
        self.assertGreater(data['49/50']['strict_radius_limit'],.4555)
        self.assertGreater(data['97/100']['strict_radius_limit'],.473)
    def test_monotonicity_rational_samples(self):
        p=[factor(Q(k,100)) for k in range(1,100)]
        self.assertTrue(all(0<a<b<1 for a,b in zip(p,p[1:])))
    def test_bad_q(self):
        for q in (Q(0),Q(1),Q(-1)):
            with self.assertRaises(ValueError):factor(q)
if __name__=='__main__':unittest.main()
