"""OpenAI Codex. Retain cubic terms in the gain normalization."""
from fractions import Fraction as Q

def cap(gain):
    assert gain>=0
    return Q('.471861653452682')/(1+gain+gain**2/2+gain**3/6)

if __name__=='__main__':
    assert __debug__
    gain=Q('.000011470876517') # corner_disks.py
    assert cap(gain)<Q('.471856240817')
    print(float(cap(gain)))
