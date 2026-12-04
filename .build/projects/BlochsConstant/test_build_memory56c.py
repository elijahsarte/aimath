"""Memory-pressure build scheduling tests; no Lean installation needed."""
import argparse
import contextlib
import io
import sys
import unittest
from unittest.mock import patch
import verify_build as v


class FakeProcess:
    def __init__(self, output, code=0):
        self.stdout = io.StringIO(output)
        self.code = code
    def wait(self):
        return self.code


class BuildMemory56c(unittest.TestCase):
    def test_windows_default_and_override(self):
        inherited = {'PATH': 'shared', 'LEAN_NUM_THREADS': '8'}
        env = v.build_environment('win32', inherited)
        self.assertEqual(env, {'PATH': 'shared', 'LEAN_NUM_THREADS': '1'})
        self.assertEqual(inherited['LEAN_NUM_THREADS'], '8')
        self.assertEqual(v.build_environment('win32', inherited, 2)['LEAN_NUM_THREADS'], '2')

    def test_nonwindows_inherits(self):
        self.assertEqual(v.build_environment('linux', {'PATH': 'shared'}), {'PATH': 'shared'})
        self.assertEqual(v.build_environment('linux', {'LEAN_NUM_THREADS': '4'})['LEAN_NUM_THREADS'], '4')
        self.assertEqual(v.build_environment('linux', {}, 1)['LEAN_NUM_THREADS'], '1')

    def test_invalid_threads(self):
        for bad in ('0', '-1', 'no', '1.5'):
            with self.subTest(bad=bad), self.assertRaises(argparse.ArgumentTypeError):
                v.positive_threads(bad)
        self.assertEqual(v.positive_threads('2'), 2)

    def test_stages_preserve_full_inventory(self):
        sources = {'BlochFresh.lean', 'BlochFresh/GreenMeasurableCore56.lean',
                   'BlochFresh/ConditionalShift56.lean', 'BlochFresh/Core.lean'}
        serial = v.build_plan(sources, True)
        parallel = v.build_plan(sources, False)
        self.assertEqual(len(serial), 3)
        self.assertEqual(serial[0][1], ['lake', 'build', '+BlochFresh.GreenMeasurableCore56'])
        self.assertEqual(serial[1][1], ['lake', 'build', '+BlochFresh.ConditionalShift56'])
        self.assertEqual(serial[-1], parallel[0])
        self.assertEqual(set(serial[-1][1][3:]), {'+'+r[:-5].replace('/', '.') for r in sources})
        self.assertEqual(len(v.build_plan({'BlochFresh.lean'}, True)), 1)

    def run_failure(self, outputs, expected_count):
        out = io.StringIO()
        with patch.object(sys, 'argv', ['verify_build.py', '--build-threads', '1']), \
             patch.object(v.shutil, 'which', return_value='lake'), \
             patch.object(v.subprocess, 'Popen', side_effect=outputs) as launch, \
             patch.object(v, 'verify_external_certificates') as replay, \
             contextlib.redirect_stdout(out):
            result = v.main()
        self.assertEqual(result, 1)
        self.assertEqual(launch.call_count, expected_count)
        self.assertTrue(all(c.kwargs['env']['LEAN_NUM_THREADS']=='1' for c in launch.call_args_list))
        replay.assert_not_called()
        self.assertIn('BUILD GATE: FAIL', out.getvalue())
        self.assertNotIn('=== BLOCH CONSTANT: GLOBAL BOUNDS ===', out.getvalue())
        return launch.call_args_list, out.getvalue()

    def test_allocation_failure_stops_before_replay(self):
        self.run_failure([FakeProcess('Lean version test\n'),
                          FakeProcess("error: failed to allocate 417896 bytes for file 'Opens.olean'\n",1)],2)

    def test_warning_in_stage_stops_even_on_zero_exit(self):
        self.run_failure([FakeProcess('Lean version test\n'),
                          FakeProcess('warning: regression\n')],2)

    def test_final_full_build_still_required(self):
        calls,_ = self.run_failure([FakeProcess('Lean version test\n'),
                           FakeProcess('Build completed successfully.\n'),
                           FakeProcess('Build completed successfully.\n'),
                           FakeProcess('error: final graph failure\n',1)],4)
        sources = set(v.project_lean_inventory(v.ROOT)[0])
        self.assertEqual(calls[1].args[0], v.build_plan(sources, True)[0][1])
        self.assertEqual(calls[2].args[0], v.build_plan(sources, True)[1][1])
        self.assertEqual(calls[3].args[0][:3], ['lake','build','BlochFresh'])

if __name__ == '__main__':
    unittest.main()
