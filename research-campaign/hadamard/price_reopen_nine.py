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
