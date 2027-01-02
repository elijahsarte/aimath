import unittest,json,copy
from fractions import Fraction as Q
import cover24 as c
from central24 import check

class Research24Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=c.certify()
        cls.data=json.loads((c.ROOT/'joint_extension24.json').read_text())
    def test_exact_coverage(self):
        self.assertEqual(self.report['new_cells'],176)
        self.assertEqual(self.report['new_duals'],193)
        self.assertEqual(Q(self.report['resolved_fraction']),Q(875346709,960000000))
        self.assertEqual(Q(self.report['resolved_fraction'])+Q(self.report['remaining_fraction']),1)
    def test_duplicate_cell_rejected(self):
        d=copy.deepcopy(self.data);d['cells'].append(d['cells'][0])
        with self.assertRaises(AssertionError):c.certify(d)
    def test_missing_record_rejected(self):
        d=copy.deepcopy(self.data);d['records'].pop()
        with self.assertRaises(AssertionError):c.certify(d)
    def test_outside_frontier_rejected(self):
        d=copy.deepcopy(self.data);d['cells'][0]=['0','3/5','0','1']
        with self.assertRaises(AssertionError):c.certify(d)
    def test_central_exact(self):
        r=check();self.assertEqual(r['face_cases'],27)
        self.assertLess(Q(r['upper_candidate']),Q('0.471861575124'))
if __name__=='__main__':unittest.main()
