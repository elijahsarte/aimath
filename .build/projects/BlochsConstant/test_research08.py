"""Exact scalar regressions; not a proof of the analytic premises."""
from fractions import Fraction as F
import unittest

def chart_parameters(R, d):
    if not 0 < R < d:
        raise ValueError('strict radius loss required')
    s = (1 + R/d)/2
    t = (1+s)/2
    e = min(R/2, (d*s-R)/2, d*(t-s)/2)
    return s,t,e

class Research08(unittest.TestCase):
    def test_positive_margins(self):
        for d in [F(1,10),F(46,100),F(1),F(2)]:
            for k in [F(1,100),F(1,2),F(999999,1000000)]:
                R = d*k
                s,t,e = chart_parameters(R,d)
                self.assertTrue(0<s<t<1 and 0<e<R and R+e<=d*s and e/(t-s)<d)
    def test_reject_no_loss(self):
        for R in [F(0),F(1),F(2)]:
            with self.assertRaises(ValueError): chart_parameters(R,F(1))
    def test_soft_barrier_margin(self):
        # For any candidate radius beyond U+e there is a Cauchy circle
        # with e < rho < r-U, contradicting 1 <= e/rho.
        for U in [F(0),F(1,3),F(1)]:
            for e in [F(0),F(1,1000),F(1,2)]:
                r = U+e+F(1,1000000)
                rho = (e+r-U)/2
                self.assertTrue(0<rho and e<rho<r-U and e/rho<1)
    def test_normalization_error(self):
        a2 = F(1,25); pder=F(13,10); e=F(1,1000); gap=F(1,10)
        N=(1-a2)*(pder-e/gap)
        self.assertEqual(N,F(1548,1250))
        self.assertGreater(N,0)

if __name__ == '__main__': unittest.main()
