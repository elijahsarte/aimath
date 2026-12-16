"""OpenAI Codex. Test a shear opposing the seventh isolated variation."""
from direct_price import signed_direct,signed_inputs
from direct_correction import correction, AG, Q

W=[0,5997,8667,6547,1298,3560,3152,-1033]
if __name__=='__main__':
    assert __debug__
    signed_inputs([0]*7+[1])
    gain=signed_direct(W)
    extra=correction(W,Q('1.01145'))
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)))
    assert gain>Q('.00000994089320')
    assert extra>Q('.00000081290242')
    assert gain+extra>Q('.00001075379563')
    assert AG/(1+gain+extra)<Q('.471856579204')
