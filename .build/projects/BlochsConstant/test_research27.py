import unittest,json,copy
from fractions import Fraction as Q
from cover27 import certify,verify_partition,ROOT
from critical26 import p
from search27 import frontier
from wide_cover19 import parse_cells

class Research27(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=certify();cls.d=json.loads((ROOT/'joint_extension27.json').read_text())
    def test_exact_frontier(self):
        self.assertEqual(self.report['new_cells'],66)
        self.assertEqual(self.report['new_duals'],87)
        self.assertEqual(self.report['subdivided_certified_cells'],36)
        self.assertEqual(Q(self.report['resolved_fraction']),Q(19075021,19200000))
    def test_partition_hole(self):
        _,parents=frontier();yes=parse_cells(self.d['cells']);no=parse_cells(self.d['uncovered'])
        with self.assertRaises(AssertionError):verify_partition(parents,yes,no[:-1])
    def test_overlap(self):
        _,parents=frontier();yes=parse_cells(self.d['cells']);no=parse_cells(self.d['uncovered'])
        with self.assertRaises(AssertionError):verify_partition(parents,yes,no+[yes[0]])
    def test_missing_record(self):
        bad=copy.deepcopy(self.d);bad['records'].pop()
        with self.assertRaises(AssertionError):certify(bad)
    def test_six_individual_factors(self):
        R=Q(999,1000); lower=Q(51,100)*R
        for r in (577,650,760,850,900,940):
            lower*=p(Q(r,1000)/R)
        self.assertGreater(lower,Q(4612,10000))
if __name__=='__main__':unittest.main()
