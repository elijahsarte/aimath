"""OpenAI Codex. Combine the closer strip floor with the directed transport cap."""
from fractions import Fraction as Q
from sys import argv
from log_cap import cap

FAR_CAP = Q('.4718562315510407637379657502')  # transport_search.py --far
FAR_INCREMENT_MAX = Q('1.2e-17')  # 6 × amplitude 10^-6 × mass upper 2e-12
CLOSER_INCREMENT = Q('4.3e-14')  # closer_strip.py
BASE_FLOOR = Q('.00001149051369577')


if __name__ == '__main__':
    assert __debug__
    if '--replay' in argv:
        from closer_strip import multiple_gain
        from far_strip import added_gain
        assert added_gain() < FAR_INCREMENT_MAX
        assert multiple_gain() > CLOSER_INCREMENT
    assert cap(BASE_FLOOR+FAR_INCREMENT_MAX) > FAR_CAP
    upper = cap(BASE_FLOOR+CLOSER_INCREMENT)
    assert upper < Q('.471856231551021')
    print(float(upper))
