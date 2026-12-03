import json, copy, unittest
from pathlib import Path
from fractions import Fraction
import radial17
from lower_replay17 import TARGET, sector_pass

class WindingTests(unittest.TestCase):
    def test_exact(self):
        result=radial17.certify()
        self.assertEqual(result['rows'],69)
        self.assertGreater(result['moment_lower'], .448507)
    def test_bad_multiplier(self):
        d=json.loads((radial17.ROOT/'radial_dual17.json').read_text())
        d['rows'][0][-1]='-1'
        with self.assertRaises(AssertionError): radial17.verify(d)
    def test_bad_phase(self):
        d=json.loads((radial17.ROOT/'radial_dual17.json').read_text())
        d['rows'][0][2]+=1
        with self.assertRaises(AssertionError): radial17.verify(d)
    def test_wrong_radius(self):
        d=json.loads((radial17.ROOT/'radial_dual17.json').read_text()); d['radius']='59/100'
        with self.assertRaises(AssertionError): radial17.verify(d)
    def test_replay_threshold(self):
        self.assertGreaterEqual(Fraction(float(TARGET)),Fraction(TARGET))
        self.assertFalse(sector_pass('sector 4: PASS > 0.015303; certified_boxes=100, open=0',4,TARGET))
        self.assertTrue(sector_pass('sector 4: PASS > 0.01549; certified_boxes=100, open=0',4,TARGET))
if __name__=='__main__': unittest.main()
