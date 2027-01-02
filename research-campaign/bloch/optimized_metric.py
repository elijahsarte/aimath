"""OpenAI Codex. Exact pricing independent of the floating point search."""
from metric_price import tests, Q, AG
from direct_price import signed_direct

W = [0,6122,9035,6980,1083,3294,3017,-1178]

if __name__=='__main__':
    assert __debug__
    gain = signed_direct(W)
    extra = tests(W,rescale=True,translated=True)
    print(W,float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert gain>Q('.000009876247806')
    assert extra>Q('.000001186465583')
    assert gain+extra>Q('.000011062713389')
    assert AG/(1+gain+extra)<Q('.471856433441')
