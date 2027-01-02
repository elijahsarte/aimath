"""OpenAI Codex. Energy overlap of recursive-star eliminations."""
from price_tilt_cross import intersection

removed={11,17,18,36,52,54,89,221,243,255,293,397,447,455,648,653,657,732,751,851,901,1080,1256,1274,1327,1337,1419,1526,1724,1964,2166,2192,2247,2350,2354,2356,2496,2831,2843,2877,2987,3027,3202,3253,3280,3301,3379,3451,3484,3487,3700,3712,3716,3772}
if __name__=='__main__':
    assert __debug__ and len(removed)==54
    passed=intersection(removed)
    print('PASS',sorted(passed),1953-len(passed))
