import unittest,json
from fractions import Fraction as Q
from unittest.mock import patch
import cover29 as c
from verify_build import lower29_audit
from upper29 import check
class Research29(unittest.TestCase):
 def test_partition(self):
  g,h,l,r,s,n=c.prepare();self.assertEqual((sum(map(len,g)),len(h),len(l),len(r),n),(1221,37,144,51,241));self.assertGreaterEqual(c.qmin(c.E,c.P,c.C,c.CAP,s,Q(1)),c.T)
 def test_missing_cell(self):
  original=c.read
  def bad(name):
   d=original(name)
   if name=='joint_refinement29.json':d['cells'].pop()
   return d
  with patch.object(c,'read',bad),self.assertRaises(AssertionError):c.prepare()
 def test_upper(self):
  self.assertEqual(check()['face_cases'],27)
 def test_promotion(self):
  registry=json.loads((c.ROOT/'verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_joint18 radial_simple_fiber17 lp_projection29 moment_projection29 partition29'.split();log="info: 'BlochFresh.global_lower29' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  self.assertTrue(lower29_audit(log,registry,{'cover29.py'}));self.assertFalse(lower29_audit(log,registry,set()));self.assertFalse(lower29_audit(log.replace('partition29','three_axis_inputs15'),registry,{'cover29.py'}));self.assertFalse(lower29_audit('',registry,{'cover29.py'}))
if __name__=='__main__':unittest.main()
