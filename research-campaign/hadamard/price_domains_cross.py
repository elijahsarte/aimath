"""OpenAI Codex. Energy overlap of restricted-domain eliminations."""
from price_tilt_cross import intersection

domains={29,217,232,408,457,1088,1613,2407,2480,2556,2572,2844,2875,2998,3721,3751,3773}
if __name__=='__main__':
    assert __debug__ and len(domains)==17
    passed=intersection(domains)
    print('PASS',sorted(passed),1995-len(passed))
