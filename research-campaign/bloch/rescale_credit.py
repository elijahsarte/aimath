"""OpenAI Codex. Scale shears using the quadratic correction energy."""
from direct_correction import direct, correction, AG, Q
W=[0,5986,8612,6521,1304,3565,3150,0]

if __name__=='__main__':
    assert __debug__
    gain=direct(W)
    extra=correction(W,Q('1.01134'))
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)))
    assert gain>Q('.00000993089754')
    assert extra>Q('.00000081134243')
    assert gain+extra>Q('.00001074223997')
    assert AG/(1+gain+extra)<Q('.471856584657')
