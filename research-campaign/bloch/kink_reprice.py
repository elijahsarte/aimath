"""OpenAI Codex. Reprice a fixed candidate from explore_kink.py."""
from metric_price import tests, Q, AG
from direct_price import signed_direct

W = [0,6122,9035,6980,1083,3294,3017,-1178]

if __name__=='__main__':
    assert __debug__
    gain = signed_direct(W)
    extra = tests(W)
    print(W,float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert gain>Q('.000009876247806')
    assert extra>Q('.000001154869611')
    assert gain+extra>Q('.000011031117417')
    assert AG/(1+gain+extra)<Q('.471856448349')
