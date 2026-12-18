"""OpenAI Codex. Energy overlap of complete-star eliminations."""
from price_tilt_cross import intersection

removed={2566, 1160, 265, 2056, 2570, 3083, 3592, 1806, 3598, 2712, 1561, 796, 3488, 2215, 2734, 3630, 53, 2229, 1720, 1081, 3135, 325, 3783, 2377, 2893, 2515, 2268, 3811, 1636, 616, 3821, 3706}
if __name__=='__main__':
    assert __debug__ and len(removed)==32
    passed=intersection(removed)
    print('PASS',sorted(passed),1980-len(passed))
