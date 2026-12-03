import unittest
from fractions import Fraction as Q
from critical_slit12 import one, two, check

class CriticalSlitTests(unittest.TestCase):
    def test_targets(self):
        self.assertEqual(len(check()), 3)
    def test_limit_at_unit_radius(self):
        self.assertEqual(one(Q(1),Q(1,2)), Q(51,100)*Q(8,9))
        self.assertEqual(two(Q(1),Q(1,2)), Q(51,100)*Q(4,5))
    def test_monotonicity_rational_grid(self):
        for i in range(1, 98):
            d, D = Q(i,100), Q(i+1,100)
            self.assertLess(one(Q(1),d), one(Q(1),D))
            self.assertLess(two(Q(1),d), two(Q(1),D))
    def test_invalid_domains(self):
        for fun in (one,two):
            for R,d in [(Q(1),Q(0)), (Q(1),Q(1)),(Q(2),Q(1))]:
                with self.assertRaises(ValueError): fun(R,d)

if __name__ == '__main__': unittest.main()
