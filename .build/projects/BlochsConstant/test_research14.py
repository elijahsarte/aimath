import unittest
from fractions import Fraction as Q
from research14 import check

class Research14Tests(unittest.TestCase):
    def test_upper_strictly_improves_13(self):
        r = check()
        self.assertLess(Q(r['upper_candidate']), Q('.471861627206'))
        self.assertGreater(Q(r['gain']), Q('0'))
    def test_weighted_groups(self):
        rows = check()['weighted_puncture_exclusions']
        self.assertEqual(len(rows), 2)
        for row in rows:
            self.assertGreater(Q(row['witness']), Q('.455'))
    def test_report_label(self):
        from pathlib import Path
        self.assertIn('Revision 14 research candidate (new external analytic hypothesis)', (Path(__file__).parent/'verify_build.py').read_text())
