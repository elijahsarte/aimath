import unittest
from fractions import Fraction as Q

class Research07Tests(unittest.TestCase):
    def test_sample_error_budget(self):
        for s in [Q(0), Q(1,2), Q(3,4), Q(99,100)]:
            M = 1/(1-s*s)
            for eps in [Q(1,100), Q(1,100000)]:
                eta = eps/(8*(M+1))
                self.assertLess(eps/2+2*M*eta, eps)
    def test_cauchy_margin(self):
        s,t,e,m = Q(3,4),Q(7,8),Q(1,10000),Q(1,100)
        self.assertLess(e/(t-s),m)
    def test_weighted_radius_cap(self):
        R,N,d = Q(1),Q(9,4),Q(5,2)
        self.assertLessEqual(R/d,R/N)

if __name__ == '__main__': unittest.main()
