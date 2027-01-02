"""Regression tests for the reporting gate; no Lean installation required."""
import contextlib
import copy
import io
import json
import sys
import unittest
from unittest.mock import patch
import verify_build as v


class Process:
    def __init__(self, output, code=0):
        self.stdout = io.StringIO(output)
        self.code = code
    def wait(self):
        return self.code


class BoundsReportTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads((v.ROOT / 'verification-manifest.json').read_text(encoding='utf-8'))

    def run_gate(self, build_output, code=0):
        output = io.StringIO()
        with patch.object(sys, 'argv', ['verify_build.py']), \
             patch.object(v.shutil, 'which', return_value='lake'), \
             patch.object(v.subprocess, 'Popen', side_effect=[Process('Lean version test\n'), Process(build_output, code)]) as process, \
             patch.object(v, 'verify_external_certificates'), \
             contextlib.redirect_stdout(output):
            result = v.main()
        self.assertEqual(process.call_count, 2)
        self.assertEqual(process.call_args_list[1].args[0][:2], ['lake', 'build'])
        return result, output.getvalue()

    def test_success_reports_bounds(self):
        rc, output = self.run_gate('Build completed successfully (18333 jobs).\n')
        self.assertEqual(rc, 0)
        self.assertIn('0.448312701892 <= B < 0.471861652113', output)
        self.assertLess(output.index('BUILD GATE: PASS'), output.index('=== BLOCH CONSTANT: GLOBAL BOUNDS ==='))
        self.assertIn('improvement in this project: NONE', output)
        self.assertIn('Paper-derived project interval (published theorem dependencies): 0.448312701892 <= B <= 0.471861651863', output)
        self.assertIn('Research-derived interval (signed-shear analytic bridge): 0.448312701892 <= B <= 0.471861627206', output)

    def test_cached_success_also_reports_bounds(self):
        rc, output = self.run_gate('Replayed BlochFresh\nBuild completed successfully.\n')
        self.assertEqual(rc, 0)
        self.assertEqual(output.count('=== BLOCH CONSTANT: GLOBAL BOUNDS ==='), 1)

    def test_short_axiom_success_reports_bounds(self):
        rc, output = self.run_gate("info: BlochFresh/ExternalRegional09.lean:28:0: 'BlochFresh.relaxed_cell_46_external' depends on axioms: [propext, regional09_circle_data, Classical.choice, Quot.sound]\nBuild completed successfully.\n")
        self.assertEqual(rc, 0)
        self.assertIn('=== BLOCH CONSTANT: GLOBAL BOUNDS ===', output)
    def test_failure_blocks_report(self):
        for log, code in [('error: build failed\n', 1), ('warning: regression\n', 0), ('info: theorem depends on axioms: [sorryAx]\n', 0)]:
            with self.subTest(log=log):
                rc, output = self.run_gate(log, code)
                self.assertEqual(rc, 1)
                self.assertNotIn('=== BLOCH CONSTANT: GLOBAL BOUNDS ===', output)

    def test_lower_rounding_not_inward(self):
        bad = copy.deepcopy(self.manifest)
        bad['bounds_report']['literature_lower']['decimal_outward'] = '0.448312701893'
        with self.assertRaises(ValueError):
            v.bounds_report(bad)

    def test_unreviewed_improvement_rejected(self):
        bad = copy.deepcopy(self.manifest)
        bad['bounds_report']['new_unconditional_improvement'] = {'upper':'0.471861651863'}
        with self.assertRaises(ValueError):
            v.bounds_report(bad)


if __name__ == '__main__':
    unittest.main()
