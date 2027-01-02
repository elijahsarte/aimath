import unittest, json, copy
from fractions import Fraction as Q
import joint18, fan18
class JointTests(unittest.TestCase):
    def test_triples_balanced(self):
        for t in (Q(0),Q(1,5),Q(3,5)):
            for v in (Q(0),Q(1,4),Q(1)):
                u,p=joint18.triple(t,v)
                self.assertEqual(sum(p),1)
                self.assertEqual(sum(w*x for w,(x,y) in zip(p,u)),0)
                self.assertEqual(sum(w*y for w,(x,y) in zip(p,u)),0)
    def test_exact_certificate(self):
        r=joint18.certify();self.assertEqual(len(r['boxes']),9)
        self.assertGreater(min(b['point_lower'] for b in r['boxes']),.449)
    def test_bad_multiplier(self):
        d=json.loads((joint18.ROOT/'joint_duals18.json').read_text())['records'][0]
        d['dual'][0][1]='-1'
        with self.assertRaises(AssertionError):joint18.verify_one(d)
    def test_bad_box(self):
        d=json.loads((joint18.ROOT/'joint_duals18.json').read_text())['records'][0];d['halfwidth']='1/10'
        with self.assertRaises(AssertionError):joint18.verify_one(d)
    def test_bad_extra_phase(self):
        d=json.loads((joint18.ROOT/'joint_duals18.json').read_text())['records'][5];d['extra'][0][2]+=1
        with self.assertRaises(AssertionError):joint18.verify_one(d)
    def test_fan(self):
        r=fan18.check();self.assertEqual(r['wedges'],162);self.assertEqual(r['matrix_pairs_per_six_wedges'],4374)
    def test_lipschitz(self):
        r=joint18.lipschitz_check();self.assertLess(r['t_lipschitz_upper'],20);self.assertLess(r['v_lipschitz_upper'],20)
if __name__=='__main__':unittest.main()
