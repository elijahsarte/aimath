from pathlib import Path
s=Path('.coupled41b.py').read_text()
with Path('inverse_contact_shifted.py').open('x')as o:
 print('''"""OpenAI Codex. Extended angle grid for the coupled curvature price."""
from inverse_contact_coupled import (Q,B,FLOOR,INTERIOR,S,U,T,XI,END,support,cover,
    joint,transfer,north,pair,exterior,mix,pairmean,previous,east as coupled,
    region,finish,inside,base)
''',file=o)
 print(s[s.index('DATA={'):s.index('def support')].strip(),file=o)
 print("""
TARGET=Q('.452752')

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    assert (XI,U,T)==(Q(1,400),5,7) and Q('.11')<END<Q('.24')
    assert len(DATA)==8
    for t in DATA:support(t,DATA)
    assert cover(joint(transfer(p)),TARGET,42,DATA)==(48,0,13,0,2,27,None)
    print('conditional eastern comparison',TARGET,flush=True)
""",file=o)
 src=Path('inverse_contact_coupled.py').read_text()
 print(src[src.index("if __name__"):].replace('    previous(p)','    previous(p)\n    coupled(p)').strip(),file=o)
