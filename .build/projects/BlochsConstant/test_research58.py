import unittest
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from conditional_cover56 import lower

class Research58(unittest.TestCase):
    def test_new_rational_duals(self):
        records=json.loads(Path('conditional58_data.json').read_text())
        self.assertEqual(len(records),len({(Q(r['t']),Q(r['v'])) for r in records}))
        self.assertTrue(records)
        for r in records:
            self.assertGreater(lower(r),Q('.4485608'))

    def test_common_annulus_ratio(self):
        # The logarithmic bound is equivalent to these exact ratio inequalities.
        for a in [Q(i,20) for i in range(1,20)]:
            for r,s in product([Q(i,20) for i in range(1,20)], repeat=2):
                if a<=r and a<=s:
                    self.assertLessEqual(a,s/r)
                    self.assertLessEqual(s/r,1/a)

    def test_radial_stretch_properness(self):
        # For the disk map r -> r^p, b=max(a,a^(1/p)); choose a=c^p.
        for p,c,r in product(range(1,6),[Q(i,10) for i in range(1,10)],[Q(i,20) for i in range(1,20)]):
            a=c**p;b=max(a,c)
            self.assertLess(b,1)
            self.assertGreaterEqual(b,a)
            if r>b:
                self.assertGreater(r**p,a)
                self.assertGreaterEqual((r**p)/r,a)
                self.assertLessEqual((r**p)/r,1/a)

    def test_named_promotion(self):
        from verify_build import lower58_audit
        from replay_radius58 import T58,T57,check_sources58
        self.assertGreater(T58,T57)
        check_sources58()
        reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection58 shifted_projection56 shifted_simple_fiber52'.split()
        log="info: 'BlochFresh.global_lower58' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        check={'replay_radius47.py','replay_radius56.py','replay_radius58.py'}
        self.assertTrue(lower58_audit(log,reg,check))
        for k in check:self.assertFalse(lower58_audit(log,reg,check-{k}))
        self.assertFalse(lower58_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,check))

    def test_new_staged_targets(self):
        from verify_build import build_plan
        sources={'BlochFresh.lean','BlochFresh/ConditionalShift58.lean','BlochFresh/GreenBoundary58.lean','BlochFresh/ConditionalShift57.lean','BlochFresh/GreenAreaTransport57.lean'}
        plan=build_plan(sources,True)
        self.assertEqual(len(plan),3)
        self.assertEqual(plan[0][1],['lake','build','+BlochFresh.GreenBoundary58'])
        self.assertEqual(plan[1][1],['lake','build','+BlochFresh.ConditionalShift58'])
        self.assertEqual(set(plan[2][1][3:]),{'+'+r[:-5].replace('/','.') for r in sources})

if __name__=='__main__':unittest.main()
