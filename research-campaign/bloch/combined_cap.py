"""OpenAI Codex. Combine independently verified disjoint supports and strip gain."""
from fractions import Fraction as Q
from log_cap import cap

base=Q('.000011470876517') # corner_disks.py
rays=Q('.000000003060075') # interior_rays.py
factor=Q('1.0005414') # angular_tensor.py
direct=Q('.000000000227436') # precision_direct.py
value=base+factor*rays+direct

if __name__=='__main__':
    assert __debug__
    print(float(value),float(cap(value)))
    assert value>Q('.000011474165684')
    assert cap(value)<Q('.471856239265')
