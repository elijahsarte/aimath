import json
import unittest
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from conditional_cover56 import lower, THRESHOLD
from conditional_cover53 import lower as lower53, THRESHOLD as H53
from shifted56 import lower as shifted_lower, TARGET, THRESHOLD as HS
from shifted53 import lower as shifted_lower53

class Research56(unittest.TestCase):
    def test_threshold_retuning(self):
        self.assertEqual(THRESHOLD, HS)
        self.assertGreater(THRESHOLD, H53)
        rows=json.loads(Path('conditional56_data.json').read_text())
        self.assertEqual(len(rows),len({(r['t'],r['v']) for r in rows}))
        for r in rows:
            self.assertGreaterEqual(lower(r),lower53(r))
        data=json.loads(Path('shifted_circle52.json').read_text())
        for r in data['records'][::8]:
            self.assertLessEqual(shifted_lower(r,data['extra']),shifted_lower53(r,data['extra']))
    def test_inverse_chain(self):
        # Exact complex arithmetic as pairs of rationals: H'(K(z)) K'(z)=G'(z).
        def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
        def inv(a):
            n=a[0]**2+a[1]**2
            return (a[0]/n,-a[1]/n)
        for a,b,c,d in product([Q(-2,3),Q(0),Q(5,4)],repeat=4):
            h,g=(a,b),(c,d)
            if h==(0,0):continue
            k=mul(inv(h),g)
            self.assertEqual(mul(h,k),g)
            self.assertEqual(k==(0,0),g==(0,0))
    def test_tensor_entries(self):
        for p,q,r,s,x,y,u,v in product([Q(-1,2),Q(1,3)],repeat=8):
            J=p*s-q*r
            if J<=0:continue
            a,b,c=(s*s+q*q)/J,-(s*r+q*p)/J,(r*r+p*p)/J
            self.assertEqual(a*c-b*b,1)
            self.assertEqual(a*x*x+2*b*x*y+c*y*y,((s*x-r*y)**2+(-q*x+p*y)**2)/J)
            self.assertEqual((a-1)*x*u+b*(x*v+y*u)+(c-1)*y*v,a*x*u+b*(x*v+y*u)+c*y*v-(x*u+y*v))
    def test_named_promotion(self):
        from verify_build import lower56_audit
        from replay_radius56 import T56,T55,check_sources56
        self.assertGreater(T56,T55)
        check_sources56()
        reg=json.loads(Path('verification-manifest.json').read_text())['external_axioms']
        names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_partition47 radius_projection56 shifted_projection56 shifted_simple_fiber52'.split()
        log="info: 'BlochFresh.global_lower56' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
        check={'replay_radius47.py','replay_radius56.py'}
        self.assertTrue(lower56_audit(log,reg,check))
        for k in check:self.assertFalse(lower56_audit(log,reg,check-{k}))
        self.assertFalse(lower56_audit(log.replace('shifted_simple_fiber52','three_axis_inputs15'),reg,check))
if __name__=='__main__':unittest.main()
