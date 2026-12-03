import unittest, json, copy
from unittest.mock import patch
import verify_build as v

class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.manifest=json.loads((v.ROOT/'verification-manifest.json').read_text())
        self.registry=v.validate_registry(self.manifest)
    def test_documented_accepted(self):
        self.assertEqual(v.check_output('info: theorem depends on axioms: [propext, BlochFresh.regional09_circle_data]',self.registry),[])
    def test_actual_shortened_lean_output(self):
        log = "info: BlochFresh/ExternalRegional09.lean:28:0: 'BlochFresh.relaxed_cell_46_external' depends on axioms: [propext, regional09_circle_data, Classical.choice, Quot.sound]"
        self.assertEqual(v.check_output(log,self.registry),[])
    def test_short_name_in_foreign_namespace_rejected(self):
        log = "info: 'Other.result' depends on axioms: [regional09_circle_data]"
        self.assertTrue(v.check_output(log,self.registry))
    def test_short_name_without_context_rejected(self):
        self.assertTrue(v.check_output('info: theorem depends on axioms: [regional09_circle_data]',self.registry))
    def test_ambiguous_namespace_rejected(self):
        reg = dict(self.registry)
        reg['BlochFresh.Inner.regional09_circle_data'] = {}
        log = "info: 'BlochFresh.Inner.result' depends on axioms: [regional09_circle_data]"
        self.assertTrue(v.check_output(log,reg))
    def test_nested_namespace_can_resolve_parent(self):
        log = "info: 'BlochFresh.Inner.result' depends on axioms: [regional09_circle_data]"
        self.assertEqual(v.check_output(log,self.registry),[])
    def test_unknown_requires_documentation(self):
        self.assertTrue(v.check_output('info: theorem depends on axioms: [unknown]',self.registry))
    def test_incomplete_proof_never_accepted(self):
        self.assertTrue(v.check_output('info: theorem depends on axioms: [sorryAx]',{'sorryAx':{}}))
    def test_missing_basis(self):
        m=copy.deepcopy(self.manifest);m['external_axioms']['BlochFresh.regional09_circle_data']['basis']=''
        with self.assertRaises(ValueError): v.validate_registry(m)
    def test_checker_invoked(self):
        with patch('regional_certificate09.certify',return_value={'arc_intervals':415}) as c:
            v.verify_external_certificates(self.registry)
            c.assert_called_once()
    def test_checker_failure_propagates(self):
        with patch('regional_certificate09.certify',side_effect=AssertionError('invalid')):
            with self.assertRaises(AssertionError): v.verify_external_certificates(self.registry)

if __name__=='__main__': unittest.main()
