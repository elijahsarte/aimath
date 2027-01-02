import unittest
from unittest.mock import patch
import verify_python as v

class HybridTests(unittest.TestCase):
    def test_success(self):
        with patch.object(v,'validate_inputs',return_value=({},'',{},set())), patch.object(v,'verify_numerical_inputs',return_value=({'checker.py'},{'ok':True})), patch('subprocess.Popen',side_effect=AssertionError('unexpected subprocess')):
            self.assertEqual(v.main(),0)
    def test_integrity_failure(self):
        with patch.object(v,'validate_inputs',return_value=1), patch.object(v,'verify_numerical_inputs') as check:
            self.assertEqual(v.main(),1)
            check.assert_not_called()
    def test_numeric_failure(self):
        with patch.object(v,'validate_inputs',return_value=({},'',{},set())), patch.object(v,'verify_numerical_inputs',return_value=1):
            self.assertEqual(v.main(),1)
    def test_exception_failure(self):
        with patch.object(v,'validate_inputs',return_value=({},'',{},set())), patch.object(v,'verify_numerical_inputs',side_effect=ValueError('invalid certificate')):
            self.assertEqual(v.main(),1)

if __name__ == '__main__':
    unittest.main()
