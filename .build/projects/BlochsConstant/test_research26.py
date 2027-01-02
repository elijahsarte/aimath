import unittest,json,copy
from fractions import Fraction as Q
from cover26 import certify,verify_partition,ROOT
from critical26 import check
from search26 import frontier
from wide_cover19 import parse_cells

class Research26(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=certify();cls.d=json.loads((ROOT/'joint_extension26.json').read_text())
    def test_exact_frontier(self):
        self.assertEqual(self.report['new_cells'],280)
        self.assertEqual(self.report['new_duals'],394)
        self.assertEqual(self.report['subdivided_certified_cells'],212)
        self.assertEqual(Q(self.report['resolved_fraction']),Q(10086347,10240000))
    def test_partition_hole(self):
        _,parents=frontier();yes=parse_cells(self.d['cells']);no=parse_cells(self.d['uncovered'])
        with self.assertRaises(AssertionError):verify_partition(parents,yes,no[:-1])
    def test_overlap(self):
        _,parents=frontier();yes=parse_cells(self.d['cells']);no=parse_cells(self.d['uncovered'])
        with self.assertRaises(AssertionError):verify_partition(parents,yes,no+[yes[0]])
    def test_missing_record(self):
        bad=copy.deepcopy(self.d);bad['records'].pop()
        with self.assertRaises(AssertionError):certify(bad)
    def test_critical_scales(self):
        out=check();self.assertEqual(len(out),5)
        self.assertTrue(all(x['minimum']>.448503 for x in out))
if __name__=='__main__':unittest.main()
