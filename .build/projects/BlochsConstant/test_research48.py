import unittest,json
from fractions import Fraction as Q
from pathlib import Path
from radius_cover47 import R,read,key,curvature,corners
from radius_dual47 import point_lower
from replay_radius47 import parse_cells,lean_cells
from moment_curvature48 import moment_curvature,cell_lower48,J
from tensor48 import check
from verify_build import lower48_audit

def direct_moment(t0,v0,axis,k):
    # Independently differentiate the unrotated triple in exact point jets,
    # then rotate by the conjugate of the first direction.
    t=J(t0,int(axis==0));v=J(v0,int(axis==1))
    def unit(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    a=unit(t);b=unit(t*v);W=a[0]/(a[0]+b[0]);diff=W*v*(1+t*t)/(1+(t*v)*(t*v));weights=((1-W+diff)/2,(1-W-diff)/2,W)
    ac=(a[0],-a[1]);atoms=((J(1),J(0)),mul(ac,ac),mul((-b[0],-b[1]),ac));r=J(0);i=J(0)
    for u,w in zip(atoms,weights):
        p=(J(1),J(0))
        for _ in range(k):p=mul(p,u)
        r=r+w*p[0];i=i+w*p[1]
    assert r.dd.a==r.dd.b and i.dd.a==i.dd.b
    return r.dd.a,i.dd.a

class Research48(unittest.TestCase):
 def test_curvature(self):
  cells=[tuple(map(Q,c)) for c in [('0','1/2000','1/5','1/4'),('39/160','157/640','794993/800000','99999/100000'),('33/80','17/40','99999/100000','1'),('127/320','2/5','29/80','59/160')]]
  improvements=0
  for c in cells:
   for axis in (0,1):
    H=moment_curvature(c,axis);self.assertLessEqual(H,curvature(c,axis));improvements+=H<curvature(c,axis)
    a,b,d,e=c
    for t,v in (*corners(c),((a+b)/2,(d+e)/2)):
     for k in range(2,9):
      x,y=direct_moment(t,v,axis,k);self.assertLessEqual((R**(k+1)/(k+1))**2*(x*x+y*y),H*H)
  self.assertGreater(improvements,0)
 def test_delta(self):
  d=read('radius_cover47_data.json');delta=read('radius_delta48.json');self.assertEqual(Q(delta['target']),Q('.448551'));self.assertEqual(len(delta['records']),22);self.assertEqual(len({key(r) for r in delta['records']}),22)
  self.assertIn(lean_cells(parse_cells(d['certified'])),Path('BlochFresh/VariableRadius47.lean').read_text());self.assertIn('radius_partition47',Path('BlochFresh/MomentCurvature48.lean').read_text());self.assertTrue(all(key(r) in {k for c in parse_cells(d['certified']) for k in corners(c)} for r in delta['records']))
 def test_reference(self):
  d=check();self.assertEqual(d['reference_gradient_checks'],80);self.assertEqual(d['cutoff_checks'],405);self.assertGreater(d['supported_weight_checks'],0)
 def test_promotion(self):
  registry=json.loads(Path('verification-manifest.json').read_text())['external_axioms'];names='canonical_representative20 center_from_radius47 radial_simple_fiber17 radius_projection48 radius_partition47'.split();log="info: 'BlochFresh.global_lower48' depends on axioms: [propext, "+', '.join(names)+", Classical.choice, Quot.sound]"
  both={'replay_radius47.py','replay_radius48.py'}
  self.assertTrue(lower48_audit(log,registry,both));self.assertFalse(lower48_audit(log,registry,{'replay_radius48.py'}));self.assertFalse(lower48_audit(log,registry,{'replay_radius47.py'}));self.assertFalse(lower48_audit(log.replace('radius_partition47','three_axis_inputs15'),registry,both));self.assertFalse(lower48_audit('',registry,both))
if __name__=='__main__':unittest.main()
