"""OpenAI Codex. Cross-check frontier and exchange repricing against energy."""
from price_tilt_cross import intersection

frontier={1774,1838,1955,3622}
exchange={299,373,439,561,658,954,989,1387,1659,1662,1774,1803,1838,1955,
          1984,1991,2134,2686,2729,3076,3614,3622,3625}

if __name__=='__main__':
    assert __debug__
    assert frontier < exchange and len(exchange)==23
    passed=intersection(exchange)
    print('PASS frontier',sorted(frontier&passed),2226-len(frontier&passed))
    print('PASS exchange',sorted(passed),2226-len(passed))
