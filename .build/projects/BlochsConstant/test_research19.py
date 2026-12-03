import unittest,json,copy
from fractions import Fraction as Q
import joint18, joint_cover19, fast_dual19, wide_cover19, adaptive_cover19

class Research19Tests(unittest.TestCase):
    def test_curvature(self):
        h,k=joint_cover19.curvature();self.assertLess(h,70);self.assertLess(k,24)
        h1,k1=joint_cover19.curvature(Q(1,4));self.assertLess(h1,h);self.assertLess(k1,k)
    def test_fixed_point_matches_fraction(self):
        data=json.loads((joint_cover19.ROOT/'joint_corners19.json').read_text())
        for r in (data['records'][0],data['records'][-1]):
            a=fast_dual19.point_lower(r);b=joint18.verify_one(r)['point_lower']
            self.assertAlmostEqual(float(a),b,places=13)
    def test_invalid_dual(self):
        r=json.loads((joint_cover19.ROOT/'joint_corners19.json').read_text())['records'][0]
        r['dual'][0][1]='-1'
        with self.assertRaises(AssertionError):fast_dual19.point_lower(r)
    def test_rectangle(self):
        r=joint_cover19.certify();self.assertEqual(r['corners'],30);self.assertEqual(r['cells'],20)
        self.assertGreater(r['min_cell_lower'],.4601)
    def test_wide(self):
        r=wide_cover19.certify();self.assertEqual(r['certified_cells'],93);self.assertEqual(r['verified_duals'],131)
        self.assertEqual(r['coverage_fraction'],'7/20')
    def test_partition_overlap(self):
        cells=[(Q(0),Q(3,5),Q(0),Q(1))]
        with self.assertRaises(AssertionError):wide_cover19.partition(cells,cells)
    def test_partition_missing(self):
        with self.assertRaises(AssertionError):wide_cover19.partition([(Q(0),Q(1,5),Q(0),Q(1))],[])
    def test_split_exact(self):
        cell=(Q(0),Q(3,5),Q(0),Q(1));a,b=adaptive_cover19.split(cell)
        wide_cover19.partition([a],[b])
if __name__=='__main__':unittest.main()
