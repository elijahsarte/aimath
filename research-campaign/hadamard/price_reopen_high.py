"""OpenAI Codex. Direct replay to 9.730 for profile 14."""
from collections import Counter
from price_reopen import pass_levels

if __name__=='__main__':
    assert __debug__
    out=pass_levels((1,3,2,15),(9708000,9715000,9720000,9725000,9730000))
    assert out[1:]==[
        (281,Counter({0:3378,2:304,4:33,6:5,8:1,'direct':12})),
        (297,Counter()),
        (337,Counter({0:3103,2:275,4:29,6:4,8:1,'direct':6})),
        (377,Counter({0:276,2:29,4:4,6:1}))]
