import unittest,json,copy
from fractions import Fraction as Q
from cover28 import certify,closed_sweep,ROOT
from rotated28 import curvature
from verify_build import lower28_audit

class Research28(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result=certify();cls.data=json.loads((ROOT/'joint_extension28.json').read_text())
        cls.registry=json.loads((ROOT/'verification-manifest.json').read_text())['external_axioms']
    def test_complete(self):
        self.assertEqual(self.result['resolved_fraction'],'1');self.assertEqual(self.result['remaining_cells'],0)
        self.assertEqual(self.result['new_cells'],86);self.assertEqual(self.result['new_duals'],120)
    def test_hole(self):
        bad=copy.deepcopy(self.data);bad['cells'].pop()
        with self.assertRaises(AssertionError):certify(bad)
    def test_missing_dual(self):
        bad=copy.deepcopy(self.data);bad['records'].pop()
        with self.assertRaises(AssertionError):certify(bad)
    def test_closed_sweep(self):
        self.assertEqual(closed_sweep([(Q(0),Q(3,5),Q(0),Q(1,2)),(Q(0),Q(3,5),Q(1,2),Q(1))]),1)
        with self.assertRaises(AssertionError):closed_sweep([(Q(0),Q(3,5),Q(0),Q(1,2)),(Q(0),Q(3,5),Q(3,4),Q(1))])
    def test_rotated_boundary(self):
        self.assertEqual(curvature((Q(1,4),Q(2,5),Q(1),Q(1)),0),0)
    def test_promotion_audit(self):
        names='canonical_representative20 center_from_joint18 radial_simple_fiber17 canonical_boxes20 extension_boxes21 moment_region_projection21 envelope_projection22 extension_boxes23 extension_boxes24 extension_boxes25 extension_boxes26 extension_boxes27 extension_boxes28 complete_partition28'.split()
        log="info: 'BlochFresh.global_lower28' depends on axioms: [propext, "+',\n '.join(names)+", Classical.choice, Quot.sound]"
        verified={d['checker'] for d in self.registry.values() if d['kind']=='external_exact_certificate'}
        self.assertTrue(lower28_audit(log,self.registry,verified))
        self.assertFalse(lower28_audit(log,self.registry,verified-{'cover28.py'}))
        self.assertFalse(lower28_audit(log.replace('complete_partition28','three_axis_inputs15'),self.registry,verified))
        self.assertFalse(lower28_audit('',self.registry,verified))
if __name__=='__main__':unittest.main()
