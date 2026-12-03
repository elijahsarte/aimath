import tempfile
import unittest
from pathlib import Path
from verify_build import project_lean_inventory

class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.write('BlochFresh.lean')
        self.write('BlochFresh/Core.lean')
        self.expected = {'BlochFresh.lean', 'BlochFresh/Core.lean'}
    def write(self, rel):
        p = self.root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.touch()
    def test_cache(self):
        self.write('BlochFresh/.lake/packages/mathlib/Mathlib.lean')
        self.assertEqual(project_lean_inventory(self.root)[0], self.expected)
    def test_nested_workspace_in_namespace(self):
        for path in ['BlochFresh/lakefile.toml', 'BlochFresh/lean-toolchain', 'BlochFresh/BlochFresh.lean', 'BlochFresh/BlochFresh/Core.lean', 'BlochFresh/.lake/packages/mathlib/Mathlib.lean']:
            self.write(path)
        self.assertEqual(project_lean_inventory(self.root)[0], self.expected)
    def test_unexpected_nested_source_still_detected(self):
        self.write('BlochFresh/BlochFresh/Core.lean')
        self.assertIn('BlochFresh/BlochFresh/Core.lean', project_lean_inventory(self.root)[0])
    def test_unexpected_active_source_still_detected(self):
        self.write('BlochFresh/Unexpected.lean')
        self.assertIn('BlochFresh/Unexpected.lean', project_lean_inventory(self.root)[0])
    def test_missing_root_detected(self):
        (self.root / 'BlochFresh.lean').unlink()
        self.assertNotIn('BlochFresh.lean', project_lean_inventory(self.root)[0])
