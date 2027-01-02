"""OpenAI Codex. Additional exact cutoffs for profile 9."""
from collections import Counter
from price_reopen import pass_levels

if __name__=='__main__':
    assert __debug__
    out=pass_levels((0,4,3,14),(9677000,9680000,9685000,9690000,9695000))
    assert out[1:]==[
        (1175,Counter({0:3723,2:348,4:37,6:6,8:2})),
        (328,Counter({0:2758,2:231,4:25,6:3})),
        (336,Counter()),
        (348,Counter({0:29,2:4,4:1}))]
    higher=pass_levels((0,4,3,14),(9677000,9695000,9700000,9710000,9720000))
    assert higher[1:]==[
        (348,Counter({0:6510,2:583,4:63,6:9,8:2})),
        (2156,Counter({0:2211,2:202,4:23,6:4,8:1})),
        (417,Counter({0:38427,2:2897,4:251,6:25,8:3,10:1,'direct':8})),
        (478,Counter({0:9005,2:792,4:82,6:11,8:3}))]
