import unittest,json,copy
from fractions import Fraction as Q
import cover23 as c
from curvature23 import curvature
from joint_cover19 import curvature as old

class Research23Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=c.certify()
        cls.data=json.loads((c.ROOT/'joint_extension23.json').read_text())
    def test_exact_coverage(self):
        self.assertEqual(self.report['new_cells'],49)
        self.assertEqual(self.report['new_duals'],59)
        self.assertEqual(Q(self.report['resolved_fraction']),Q(267908003,320000000))
        self.assertEqual(Q(self.report['resolved_fraction'])+Q(self.report['remaining_fraction']),1)
    def test_improved_curvature(self):
        for t in [Q(0),Q(1,4),Q(3,5)]:
            self.assertTrue(all(a<=b for a,b in zip(curvature(t),old(t))))
            if t>0:self.assertTrue(all(a<b for a,b in zip(curvature(t),old(t))))
    def test_duplicate_cell_rejected(self):
        d=copy.deepcopy(self.data);d['cells'].append(d['cells'][0])
        with self.assertRaises(AssertionError):c.certify(d)
    def test_outside_frontier_rejected(self):
        d=copy.deepcopy(self.data);d['cells'][0]=['0','3/5','0','1']
        with self.assertRaises(AssertionError):c.certify(d)
    def test_missing_record_rejected(self):
        d=copy.deepcopy(self.data);d['records'].pop()
        with self.assertRaises(AssertionError):c.certify(d)
if __name__=='__main__':unittest.main()
