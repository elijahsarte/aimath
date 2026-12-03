import unittest
from fractions import Fraction as Q
from angular20 import canonical,redundant,interval_lower,cell_lower,merge_cells
from wide_cover19 import partition,area
from adaptive_cover19 import cell_bound,corners

class Research20Tests(unittest.TestCase):
    def test_canonical(self):
        self.assertTrue(canonical(Q(2,5),Q(1)))
        self.assertTrue(canonical(Q(1,2),Q(4,11)))
        self.assertFalse(canonical(Q(1,2),Q(1,2)))
        self.assertFalse(canonical(Q(3,5),Q(0)))
    def test_redundancy_strict(self):
        self.assertTrue(redundant((Q(1,2),Q(3,5),Q(1,2),Q(1))))
        self.assertFalse(redundant((Q(1,2),Q(3,5),Q(4,11),Q(1))))
    def test_quadratic_min(self):
        self.assertEqual(interval_lower(Q(1),Q(1),Q(8),Q(1)),Q(0))
        self.assertEqual(interval_lower(Q(1),Q(5),Q(8),Q(1)),Q(1))
        self.assertEqual(interval_lower(Q(5),Q(1),Q(8),Q(1)),Q(1))
        self.assertEqual(interval_lower(Q(1),Q(3),Q(8),Q(1)),Q(3,4))
    def test_interpolation_not_worse(self):
        c=(Q(1,10),Q(1,5),Q(0),Q(1,10));p=dict(zip(corners(c),map(Q,['.45','.46','.47','.48'])))
        self.assertGreaterEqual(cell_lower(c,p),cell_bound(c,p))
    def test_merge(self):
        cells=[(Q(0),Q(3,10),Q(0),Q(1)),(Q(3,10),Q(3,5),Q(0),Q(1))]
        m=merge_cells(cells);self.assertEqual(len(m),1);partition(m,[]);self.assertEqual(area(cells),area(m))
    def test_merge_gap(self):
        cells=[(Q(0),Q(1,10),Q(0),Q(1)),(Q(3,10),Q(3,5),Q(0),Q(1))]
        self.assertEqual(merge_cells(cells),cells)

if __name__=='__main__':unittest.main()
