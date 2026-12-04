import unittest
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from conditional_cover56 import lower

class Research57(unittest.TestCase):
    def test_new_rational_duals(self):
        records=json.loads(Path('conditional57_data.json').read_text())
        self.assertEqual(len(records),len({(Q(r['t']),Q(r['v'])) for r in records}))
        self.assertTrue(records)
        for r in records:
            self.assertGreater(lower(r),Q('.4485596'))

    def test_signed_area_decomposition(self):
        for J,f,w in product([Q(0),Q(1,7),Q(3,2),Q(9)],[Q(-4),Q(-1,3),Q(0),Q(2,3),Q(5)],[Q(0),Q(1,5),Q(3)]):
            p=lambda x:max(x,Q(0))
            self.assertEqual(p(J*f),J*p(f))
            self.assertEqual(p(-J*f),J*p(-f))
            self.assertEqual(abs(J*f),J*abs(f))
            self.assertEqual(w*J*f,w*p(J*f)-w*p(-J*f))
    def test_discrete_weighted_transport(self):
        for a,b,c in product([Q(1,4),Q(1),Q(2)],repeat=3):
            J=[a,b,c]; masses=[Q(1,2),Q(1,3),Q(1,5)]; weights=[j*m for j,m in zip(J,masses)]
            for f in product([Q(-3),Q(0),Q(2,5)],repeat=3):
                signed=sum(m*j*x for m,j,x in zip(masses,J,f))
                self.assertEqual(signed,sum(w*x for w,x in zip(weights,f)))
                self.assertEqual(sum(m*abs(j*x) for m,j,x in zip(masses,J,f)),sum(w*abs(x) for w,x in zip(weights,f)))

    def test_named_promotion(self):
        from verify_build import lower57_audit
        from replay_radius57 import T57,T56,check_sources57
        self.assertGreater(T57,T56)
        check_sources57()
        reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection57 shifted_projection56 shifted_simple_fiber52'.split()
        log="info: 'BlochFresh.global_lower57' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        check={'replay_radius47.py','replay_radius56.py','replay_radius57.py'}
        self.assertTrue(lower57_audit(log,reg,check))
        for k in check:self.assertFalse(lower57_audit(log,reg,check-{k}))
        self.assertFalse(lower57_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,check))
    def test_new_staged_targets(self):
        from verify_build import build_plan
        sources={'BlochFresh.lean','BlochFresh/ConditionalShift57.lean','BlochFresh/GreenAreaTransport57.lean','BlochFresh/ConditionalShift56.lean','BlochFresh/GreenMeasurableCore56.lean'}
        plan=build_plan(sources,True)
        self.assertEqual(len(plan),3)
        self.assertEqual(plan[0][1],['lake','build','+BlochFresh.GreenAreaTransport57'])
        self.assertEqual(plan[1][1],['lake','build','+BlochFresh.ConditionalShift57'])
        self.assertEqual(set(plan[2][1][3:]),{'+'+r[:-5].replace('/','.') for r in sources})

if __name__=='__main__':unittest.main()
