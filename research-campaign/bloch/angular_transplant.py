"""Replay a fixed rational dual from a nearby near-antipodal corner."""
from angular_threshold import STRIP_START, WITNESS
from bridge_cover import Q, R, THRESHOLD, corners, hybrid, point_lower52, records, reprice
from moving import moving


DONOR = Q(1, 1000), Q(1, 2)
RECIPIENT = Q(1, 1000), Q(4, 5)
CELL = Q(1, 2000), Q(1, 1000), Q(4, 5), Q(9, 10)


def run():
    assert __debug__
    target, _ = WITNESS
    plain, conditional = records()
    base = {
        k: reprice(k, point_lower52(plain[k], R) if k in plain else Q(-1),
                   conditional.get(k), target, STRIP_START)
        for k in corners(CELL)
    }
    donor = conditional[DONOR]
    assert (Q(donor['t']), Q(donor['v'])) == DONOR
    row = dict(donor, t=str(RECIPIENT[0]), v=str(RECIPIENT[1]))
    multipliers = tuple(map(Q, row['lambda']))
    assert len(multipliers) == 3 and min(multipliers) >= 0
    value = hybrid(row) + (target - THRESHOLD)*sum(multipliers)
    assert value > base[RECIPIENT]
    before = moving(CELL, base)
    after = moving(CELL, {**base, RECIPIENT: value})
    assert before < Q('.448601982639')
    assert Q('.448602123314') < after < target
    assert after - before > Q('.00000014067')
    print('Old and new cell floors', float(before), float(after), flush=True)


if __name__ == '__main__':
    run()
