import unittest
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from conditional_cover56 import lower

class Research59(unittest.TestCase):
    def test_new_rational_duals(self):
        records=json.loads(Path('conditional59_data.json').read_text())
        self.assertEqual(len(records),len({(Q(r['t']),Q(r['v'])) for r in records}))
        self.assertTrue(records)
        for r in records:
            self.assertGreater(lower(r),Q('.4485608'))

    def test_frontier(self):
        from replay_radius59 import cell_lower,cell_lower48,corners,T59
        data=json.loads(Path('conditional59_data.json').read_text())
        V={(Q(r['t']),Q(r['v'])):lower(r) for r in data}
        frontier=json.loads(Path('frontier59.json').read_text())
        for old,c in frontier[:6]:
            c=tuple(map(Q,c))
            self.assertTrue(all(k in V for k in corners(c)))
            self.assertGreaterEqual(max(cell_lower(c,V),cell_lower48(c,V)),T59)

    def test_named_promotion(self):
        from verify_build import lower59_audit
        from replay_radius59 import T59,T58,check_sources59
        self.assertGreater(T59,T58)
        check_sources59()
        reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection59 shifted_projection56 shifted_simple_fiber52'.split()
        log="info: 'BlochFresh.global_lower59' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        check={'replay_radius47.py','replay_radius56.py','replay_radius59.py'}
        self.assertTrue(lower59_audit(log,reg,check))
        for k in check:self.assertFalse(lower59_audit(log,reg,check-{k}))
        self.assertFalse(lower59_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,check))

    def test_new_staged_targets(self):
        from verify_build import build_plan
        sources={'BlochFresh.lean','BlochFresh/ConditionalShift59.lean','BlochFresh/GreenZeroExtension59.lean','BlochFresh/ConditionalShift57.lean','BlochFresh/GreenAreaTransport57.lean'}
        plan=build_plan(sources,True)
        self.assertEqual(len(plan),3)
        self.assertEqual(plan[0][1],['lake','build','+BlochFresh.GreenZeroExtension59'])
        self.assertEqual(plan[1][1],['lake','build','+BlochFresh.ConditionalShift59'])
        self.assertEqual(set(plan[2][1][3:]),{'+'+r[:-5].replace('/','.') for r in sources})

if __name__=='__main__':unittest.main()
