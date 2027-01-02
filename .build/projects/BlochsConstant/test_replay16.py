import json
from pathlib import Path
import tempfile
import unittest
import zipfile
from lower_replay16 import (source_files, prepare_workspace, cached_pass, sector_pass, digest, TARGET, SCRIPT)

class ReplayTests(unittest.TestCase):
    def test_never_copies_reference_checkpoints(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/'a.zip'
            with zipfile.ZipFile(p,'w') as z:
                for n in (SCRIPT,'variable_radius_certificate.npz','dual_cert.py'):
                    z.writestr('root/src/'+n, n)
                z.writestr('root/src/vr_checkpoints/sector_00.npz','old')
                z.writestr('root/reference-run/checkpoints/sector_00.npz','old')
            files = source_files(p)
            self.assertEqual(set(files), {SCRIPT,'variable_radius_certificate.npz','dual_cert.py'})
    def test_traversal(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/'a.zip'
            with zipfile.ZipFile(p,'w') as z: z.writestr('../bad.py','')
            with self.assertRaises(ValueError): source_files(p)
    def test_wrong_threshold_sector_and_frontier(self):
        for text in ['sector 2: PASS > 0.0153; certified_boxes=100, open=0',
                     'sector 3: PASS > 0.015303; certified_boxes=100, open=0',
                     'sector 2: PASS > 0.015303; certified_boxes=100, open=1',
                     'sector 2: PASS > 0.015303; certified_boxes=0, open=0']:
            self.assertFalse(sector_pass(text,2,TARGET))
        self.assertTrue(sector_pass('sector 2: PASS > 0.015303; certified_boxes=100, open=0; elapsed=12',2,TARGET))
    def test_workspace_reuse_and_tampering(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/'work'
            prepare_workspace(p,{SCRIPT:b'original'},TARGET)
            prepare_workspace(p,{SCRIPT:b'original'},TARGET)
            with self.assertRaises(ValueError): prepare_workspace(p,{SCRIPT:b'original'},'0.015304')
            (p/SCRIPT).write_bytes(b'changed')
            with self.assertRaises(ValueError): prepare_workspace(p,{SCRIPT:b'original'},TARGET)
    def test_completed_log_tampering(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d); log=p/'sector.log'
            log.write_text('sector 2: PASS > 0.015303; certified_boxes=100, open=0')
            (p/'completion.json').write_text(json.dumps({'sector':2,'target':TARGET,'exit_code':0,'log_sha256':digest(log)}))
            self.assertTrue(cached_pass(p,2,TARGET))
            log.write_text('corrupted')
            self.assertFalse(cached_pass(p,2,TARGET))

if __name__=='__main__': unittest.main()
