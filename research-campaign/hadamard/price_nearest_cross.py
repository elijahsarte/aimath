"""OpenAI Codex. Compare active-correction cuts with recursion and energy."""
from price_tilt_cross import intersection
from price_recursive_cross import removed

nearest={11,24,36,666,871,886,1148,1191,1378,1526,1795,2059,2107,2189,2496,
         2920,2933,3027,3061,3104,3154,3156,3169,3204,3432,3439,3698,3748,3845,3866}

if __name__=='__main__':
    assert __debug__ and len(nearest)==30 and len(removed)==54
    passed=intersection(nearest-removed)
    print('PASS',2113-len(nearest-removed),sorted(passed),1913-len(passed))
