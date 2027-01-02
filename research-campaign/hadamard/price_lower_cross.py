"""OpenAI Codex. Cross-check centered lower exclusions against energy."""
from price_tilt_cross import intersection

lower={92,471,598,739,938,1166,1311,1541,1626,2337,2392,2593,2870,2873,
       2891,2945,2991,3086,3226,3282,3490,3744}
if __name__=='__main__':
    assert __debug__ and len(lower)==22
    passed=intersection(lower)
    print('PASS',sorted(passed),2201-len(passed))
